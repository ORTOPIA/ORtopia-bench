"""Check multi-location D-ALP occupancy and separate a fixed candidate policy.

The submitted positive masses and their original actions are the support of
the master's measure. All missing points have zero mass. A finite resource
dynamic program checks every parent-policy inequality, including continuous
timing and overtime decisions, without fitting or changing the policy.
"""
from itertools import product
import math
from check_common import exact_keys, need, number


class Unsupported(Exception):
    pass


def vec(row, key, size):
    values = row[key]
    need(isinstance(values, list) and len(values) == size, "Wrong dimension of " + key)
    return list(map(number, values))


def convolve(left, right):
    result = [math.inf] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] = min(result[i+j], a+b)
    return result


def separator(c, source, eta, tau, rho, fixed=None):
    """Minimum slack, for all states or for one observed state.

    This reduction applies when the original M dominates every site's
    possible load, the inactive return times, and pairwise travel slacks.
    With all order bits set to one and f_l = d_0l, every site subset can
    then attain its lower bound on q, the largest active round trip.
    """
    direct = [c.d[0][l+1] for l in range(c.L)]
    trips = [direct[l]+c.d[l+1][0] for l in range(c.L)]
    for l in range(c.L):
        bound = sum(c.ycap[k*c.L+l] + sum(c.xcap[c.ix[1,k,l,j]] for j in range(c.J[k]))
                    for k in range(c.K))
        if max(bound, trips[l]) > c.M or any(
            direct[j]+c.d[j+1][l+1] > direct[l]+c.M for j in range(c.L) if j != l
        ):
            raise Unsupported("This timing matrix needs a general routing separation oracle")
    if min(c.Q, c.U, *c.e) < 0 or min(c.target) < 1:
        raise Unsupported("The timing reduction requires nonnegative costs and service times")

    def dot(left, right):
        return math.fsum(a*b for a, b in zip(left, right))

    zero_x, zero_n = [0]*c.F, [0]*(c.H*c.T)

    def coefficients(basis):
        # Evaluate each unit vector with the source transition law.
        result = []
        for i in range(len(basis)):
            basis[i] = 1
            result.append(c.gamma * dot(tau, source.expected_next(c, zero_x, zero_n)))
            basis[i] = 0
        return result

    cx = [a-b for a, b in zip(coefficients(zero_x), tau)]
    cn = coefficients(zero_n)
    base = (c.gamma-1)*eta + c.gamma*dot(rho, c.mu)
    x, y = fixed if fixed is not None else (c.xcap, c.ycap)
    base += math.fsum(cx[i]*x[i] for i, (t, _, _, _) in enumerate(c.features)
                      if t != 1 and (fixed is not None or cx[i] < 0))

    def load_curve(k, l):
        """Minimum local cost for every possible number served.

        Each request not accepted for today can be rejected, postponed
        within its allowed target, or absent if y is free. These options
        have independent linear costs. Each unit of available stock can
        be diverted for Z, so a suffix minimum covers all diversion counts.
        """
        p = k*c.L+l
        slots = [c.ix[1,k,l,j] for j in range(c.J[k])]
        other = [c.R[k]-rho[p]] + [cn[t*c.H+p]-rho[p] for t in range(1, c.target[k])]
        if fixed is None:
            other.append(0)
        unused = min(other)
        start, cost = 0, y[p]*unused
        units = [cn[p]-rho[p]-unused]*y[p]
        if fixed is None:
            for i in slots:
                units.extend([cx[i]]*x[i])
        else:
            start = sum(x[i] for i in slots)
            cost += math.fsum(cx[i]*x[i] for i in slots)
        # Among independent bounded choices, the cheapest h units minimize
        # the cost of making exactly h additional units available.
        values = [math.inf]*start + [cost]
        for increment in sorted(units):
            values.append(values[-1]+increment)
        for i in range(len(values)-2, -1, -1):
            values[i] = min(values[i], values[i+1]+c.Z[k])
        return values

    curves = [[load_curve(k,l) for l in range(c.L)] for k in range(c.K)]
    best = math.inf
    for q in sorted(set([0]+trips)):
        # At a given threshold, making every eligible site available is
        # harmless. An unused site may be marked active under the model.
        by_type = []
        for group in curves:
            costs = [0.]
            for l, curve in enumerate(group):
                costs = convolve(costs, curve if trips[l] <= q else curve[:1])
            by_type.append(costs)
        if math.prod(map(len, by_type)) > 5_000_000:
            raise Unsupported("Resource separation exceeds the enumerated workload limit")
        for totals in product(*(range(len(row)) for row in by_type)):
            workload = q+dot(c.e, totals)
            overtime = max(0., workload-c.chi)
            if overtime <= c.overtime:
                value = base + c.Q*q + c.U*overtime + math.fsum(
                    costs[s] for costs, s in zip(by_type, totals))
                best = min(best, value)
    need(math.isfinite(best), "No feasible action for this state")
    return best


def verify(c, source, result, audit):
    values = result["variables"]
    exact_keys(values, ["policy", "d_alp"] + (["greedy"] if c.observed is not None else []), "variables")
    policy, master = values["policy"], values["d_alp"]
    exact_keys(policy, ["eta", "tau", "rho"], "policy")
    exact_keys(master, ["active_blocks", "objective"], "d_alp")
    eta = number(policy["eta"])
    tau, rho = vec(policy, "tau", c.F), vec(policy, "rho", c.H)
    for value in tau+rho:
        audit.ge("policy_nonnegative_price", value)

    sizes = {"x":c.F, "y":c.H, "r":c.H, "n":c.T*c.H, "z":c.H,
             "w":c.L, "o":c.L*c.L, "f":c.L}

    def replay(row, label):
        x,y,r,n,z,w,o,f = [vec(row, name, size) for name, size in sizes.items()]
        u,q,g = [number(row[name]) for name in ("u", "q", "g")]
        for value in f:
            audit.ge(label+"_time_nonnegative", value)
        residual, cost = source.realization_check(c, (x,y,r,n,z,w,o), u,f,q,g)
        audit.row(label+"_all_original_constraints_and_domains", residual)
        return x, y, source.expected_next(c, x, n), cost

    blocks = master["active_blocks"]
    need(isinstance(blocks, list) and blocks, "No positive mass supplied")
    masses, costs = [], []
    xm, ym = [[] for _ in tau], [[] for _ in rho]
    for block in blocks:
        exact_keys(block, list(sizes)+["u","q","g","mass"], "active block")
        m = number(block["mass"])
        need(m > 0, "Each submitted mass must be positive")
        x, y, ex, cost = replay(block, "master")
        masses.append(m)
        costs.append(m*cost)
        a = [v-c.gamma*e for v, e in zip(x,ex)]
        b = [v-c.gamma*mu for v, mu in zip(y,c.mu)]
        for i, value in enumerate(a):
            xm[i].append(m*value)
        for i, value in enumerate(b):
            ym[i].append(m*value)
        audit.ge("parent_policy_at_mass", cost, (1-c.gamma)*eta+
                 math.fsum(v*d for v,d in zip(tau+rho, a+b)))
    audit.eq("master_eq20b", (1-c.gamma)*math.fsum(masses), 1)
    for row, rhs in zip(xm+ym, c.b+c.mu):
        audit.ge("master_state_relevance", math.fsum(row), rhs)
    total = math.fsum(costs)
    dual = eta+math.fsum(v*d for v,d in zip(tau+rho, c.b+c.mu))
    audit.eq("master_parent_dual_gap", total, dual)
    audit.eq("master_objective", number(master["objective"]), total)
    audit.objective = total
    if c.observed is not None:
        greedy = values["greedy"]
        exact_keys(greedy, ["variables"], "greedy")
        raw = greedy["variables"]
        x, y = c.observed
        action = {"x":list(x), "y":list(y)}
        expected = ["u","q","g"]
        action.update({name:raw[name] for name in expected})
        for name, shape in (("r",(c.K,c.L)), ("n",(c.T,c.K,c.L)), ("z",(c.K,c.L)),
                            ("o",(c.L,c.L)), ("w",(c.L,)), ("f",(c.L,))):
            keys = [name+"["+",".join(map(str,ix))+"]"
                    for ix in product(*(range(1,d+1) for d in shape))]
            expected.extend(keys)
            action[name] = [raw[key] for key in keys]
        exact_keys(raw, expected, "greedy variables")
        _,_,ex,cost = replay(action, "greedy")
        audit.objective = cost + c.gamma*(eta+math.fsum(
            v*d for v,d in zip(tau+rho, ex+c.mu)))
    if audit.failures:
        return audit.finish(result)
    try:
        slack = separator(c, source, eta, tau, rho)
        audit.ge("parent_policy_all_states_and_actions", slack)
        if c.observed is not None:
            gap = separator(c, source, eta, tau, rho, c.observed)
            audit.eq("greedy_fixed_policy_minimum", audit.objective,
                     gap+eta+math.fsum(v*d for v,d in zip(tau+rho, list(x)+list(y))))
    except Unsupported as exc:
        return {"passed":None, "category":"unsupported", "reason":str(exc)}
    return audit.finish(result, {"scope":"Multi-location D-ALP, all parent inequalities and greedy action",
                                 "master_objective_recomputed":total,
                                 "parent_dual_objective_recomputed":dual,
                                 "minimum_parent_slack":slack})
