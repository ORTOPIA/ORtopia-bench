import math
import gurobipy as gp
from gurobipy import GRB


def _clip(x, lo, hi):
    return min(hi, max(lo, x))


def _dispatch(target, limits):
    lower = sum(lo for lo, hi in limits.values())
    width = sum(hi - lo for lo, hi in limits.values())
    fraction = _clip((target - lower) / width, 0.0, 1.0) if width else 0.0
    return {g: lo + fraction * (hi - lo) for g, (lo, hi) in limits.items()}


def _start_weights(xs, target):
    order = sorted(range(len(xs)), key=xs.__getitem__)
    weights = [0.0] * len(xs)
    if target <= xs[order[0]]:
        weights[order[0]] = 1.0
    elif target >= xs[order[-1]]:
        weights[order[-1]] = 1.0
    else:
        for a, b in zip(order, order[1:]):
            if xs[a] <= target <= xs[b] and xs[a] < xs[b]:
                w = (target - xs[a]) / (xs[b] - xs[a])
                weights[a], weights[b] = 1.0 - w, w
                break
    return weights


def build_model(data):
    d = data["derived"]
    sets = d["sets"]
    topology = d["topology"]
    buses = list(sets["I"])
    contingencies = list(sets["K"])
    segments = list(data["penalty"]["segments"])
    delta = float(data["penalty"]["delta"])
    prices = d["penalty_prices"]
    caps = d["penalty_caps"]
    scale = float(prices["P"][0])
    normalized = {typ: [float(p) / scale for p in prices[typ]] for typ in prices}
    ref = str(data["system"].get("reference_bus", buses[0]))
    if ref not in buses:
        ref = buses[0]

    kinds = ("line", "transformer")
    set_code = {"line": "E", "transformer": "F"}
    original = {typ: list(sets[set_code[typ] + "_primitive"]) for typ in kinds}
    online = {typ: list(sets[set_code[typ]]) for typ in kinds}
    original_g = list(sets["G_primitive"])
    gen_bus = {g: str(topology["i_g"][g]) for g in sets["G"]}
    gen = d["generators"]
    bd = d["buses"]

    branches = {}
    for typ in kinds:
        branches[typ] = {}
        for j in online[typ]:
            if typ == "line":
                r = d["lines"][j]
                i, h = str(topology["i_e_o"][j]), str(topology["i_e_d"][j])
                g, b = r["G"], r["B"]
                self_g = (g, g)
                self_b = (b + 0.5 * r["B_CH"],) * 2
                gc, bc = g, b
                c, s = 1.0, 0.0
                ratings = (r["R_upper"], r["R_k_upper"])
            else:
                r = d["transformers"][j]
                i, h = str(topology["i_f_o"][j]), str(topology["i_f_d"][j])
                g, b, tau = r["G"], r["B"], r["tau"]
                if not math.isfinite(tau) or tau == 0:
                    raise ValueError("Undefined transformer turns ratio")
                self_g = (g / (tau * tau) + r["G_M"], g)
                self_b = (b / (tau * tau) + r["B_M"], b)
                gc, bc = g / tau, b / tau
                c, s = math.cos(r["theta"]), math.sin(r["theta"])
                ratings = (r["s_upper"], r["s_k_upper"])
            branches[typ][j] = (i, h, self_g, self_b, gc, bc, c, s, ratings)

    m = gp.Model("signed_ac_security_dispatch")
    starts = []

    def var(start, lb=0.0, ub=GRB.INFINITY):
        x = m.addVar(lb=lb, ub=ub)
        starts.append((x, start))
        return x

    def free(start):
        return var(start, -GRB.INFINITY)

    def signed_complementarity(x, lo, hi, residual, residual_start,
                               residual_lower=-GRB.INFINITY,
                               residual_upper=GRB.INFINITY):
        if lo == hi:
            # Both bound gaps are zero, so either residual sign is permitted.
            return
        plus = var(max(0.0, residual_start), 0.0, max(0.0, residual_upper))
        minus = var(max(0.0, -residual_start), 0.0, max(0.0, -residual_lower))
        m.addConstr(residual == plus - minus)
        m.addQConstr((x - lo) * minus == 0.0)
        m.addQConstr((hi - x) * plus == 0.0)
        # With lo < hi these two products already prevent both parts
        # from being strictly positive.

    voltage_start = {}
    for i in buses:
        r = bd[i]
        lo = max(r["v_lower"], r["v_k_lower"])
        hi = min(r["v_upper"], r["v_k_upper"])
        voltage_start[i] = ((lo + hi) * 0.5 if lo <= hi
                            else (r["v_lower"] + r["v_upper"]) * 0.5)

    def scenario(k, base=None):
        emergency = k is not None
        active_g = list(sets["G_k"][k] if emergency else sets["G"])
        participating = set(sets["G_k_P"][k]) if emergency else set()
        active = {
            typ: set(sets[set_code[typ] + "_k"][k] if emergency else online[typ])
            for typ in kinds
        }
        cap_bus = caps["bus_k"][k] if emergency else caps["bus"]
        cap_branch = {
            typ: caps[typ + "_k"][k] if emergency else caps[typ] for typ in kinds
        }

        priced_terms = []
        penalty_start = 0.0

        def slack(category, limits, total_start, priced=True):
            nonlocal penalty_start
            parts = []
            remaining = total_start
            for n, bound in enumerate(limits):
                bound = float(bound)
                ub = GRB.INFINITY if math.isinf(bound) else bound
                take = min(remaining, ub)
                z = var(take, 0.0, ub)
                parts.append(z)
                remaining -= take
                if priced:
                    price = normalized[category][n]
                    priced_terms.append(price * z)
                    penalty_start += price * take
            total = var(total_start)
            m.addConstr(total == gp.quicksum(parts))
            return {"total": total, "segments": parts}

        bv = {}
        vs = {}
        vmax = {}
        vlim = {}
        outgoing_p = {i: [] for i in buses}
        outgoing_q = {i: [] for i in buses}
        outgoing_p0 = dict.fromkeys(buses, 0.0)
        outgoing_q0 = dict.fromkeys(buses, 0.0)
        by_bus = {i: [] for i in buses}

        for i in buses:
            r = bd[i]
            prefix = "v_k_" if emergency else "v_"
            lo, hi = r[prefix + "lower"], r[prefix + "upper"]
            vlim[i] = (lo, hi)
            seed = _clip(voltage_start[i], lo, hi)
            vs[i] = seed
            lim = max(abs(lo), abs(hi))
            vmax[i] = lim
            square_lo = 0.0 if lo <= 0.0 <= hi else min(lo * lo, hi * hi)
            v = var(seed, lo, hi)
            v2 = var(seed * seed, square_lo, lim * lim)
            real = var(seed, -lim, lim)
            # Rectangular coordinates encode the periodic angle exactly.
            # Theta = arg((real + j imag)/v) + 2*pi*n for any integer n
            # when v != 0. At v == 0 the angle is immaterial. Only the
            # base reference has a prescribed angle. No cycle relaxation,
            # angle window, or contingency phase reference is imposed.
            if not emergency and i == ref:
                imag = var(0.0, 0.0, 0.0)
                m.addConstr(real == v)
            else:
                imag = var(0.0, -lim, lim)
            m.addQConstr(v2 == v * v)
            m.addQConstr(real * real + imag * imag == v2)
            bv[i] = {"v": v, "v2": v2, "real": real, "imag": imag}

        branch_vars = {typ: {} for typ in kinds}
        for typ in kinds:
            for j in online[typ]:
                running = j in active[typ]
                limits = cap_branch[typ][j]
                if not running:
                    branch_vars[typ][j] = {"slack": slack("S", limits, 0.0, False)}
                    continue
                i, h, self_g, self_b, gc, bc, c, s, ratings = branches[typ][j]
                origin, dest = bv[i], bv[h]
                ri, ii = origin["real"], origin["imag"]
                rh, ih = dest["real"], dest["imag"]
                product0 = vs[i] * vs[h]
                cross_limit = vmax[i] * vmax[h]
                xr = var(product0, -cross_limit, cross_limit)
                xi = var(0.0, -cross_limit, cross_limit)
                m.addQConstr(xr == ri * rh + ii * ih)
                m.addQConstr(xi == ii * rh - ri * ih)
                rotated_r = c * xr + s * xi
                rotated_i = c * xi - s * xr
                rr0, ri0 = c * product0, -s * product0
                rating = ratings[int(emergency)]

                port_rows = []
                sv0 = 0.0
                flow = {}
                for end, bus, label, sign in ((0, i, "o", 1.0), (1, h, "d", -1.0)):
                    v, v2 = bv[bus]["v"], bv[bus]["v2"]
                    v20 = vs[bus] ** 2
                    p0 = self_g[end] * v20 - gc * rr0 - sign * bc * ri0
                    q0 = -self_b[end] * v20 + bc * rr0 - sign * gc * ri0
                    cross_bound = math.hypot(gc, bc) * cross_limit
                    pb = abs(self_g[end]) * vmax[bus] ** 2 + cross_bound
                    qb = abs(self_b[end]) * vmax[bus] ** 2 + cross_bound
                    p = var(p0, -pb, pb)
                    q = var(q0, -qb, qb)
                    m.addConstr(p == self_g[end] * v2 - gc * rotated_r
                                - sign * bc * rotated_i)
                    m.addConstr(q == -self_b[end] * v2 + bc * rotated_r
                                - sign * gc * rotated_i)
                    flow["p_" + label] = p
                    flow["q_" + label] = q
                    outgoing_p[bus].append(p)
                    outgoing_q[bus].append(q)
                    outgoing_p0[bus] += p0
                    outgoing_q0[bus] += q0
                    if typ == "line":
                        bare = rating * v
                        bare0 = rating * vs[bus]
                        bare_lower = min(rating * x for x in vlim[bus])
                    else:
                        bare = bare0 = bare_lower = rating
                    sv0 = max(sv0, math.hypot(p0, q0) - bare0)
                    port_rows.append((p, q, bare, bare0, bare_lower))

                overload = slack("S", limits, sv0)
                for p, q, bare, bare0, bare_lower in port_rows:
                    radius = var(bare0 + sv0, bare_lower)
                    m.addConstr(radius == bare + overload["total"])
                    m.addQConstr(p * p + q * q <= radius * radius)
                branch_vars[typ][j] = {"flow": flow, "slack": overload}

        for g in active_g:
            by_bus[gen_bus[g]].append(g)
        pg0, qg0 = {}, {}
        p_target, q_target = {}, {}
        shunt_start = {}
        for i in buses:
            r = bd[i]
            v20 = vs[i] ** 2
            p_target[i] = r["p_load"] + r["G_FS"] * v20 + outgoing_p0[i]
            q_target[i] = r["q_load"] - r["B_FS"] * v20 + outgoing_q0[i]

            if emergency:
                pg0.update({g: base["p_start"][g] for g in by_bus[i]})
            else:
                plimits = {}
                for g in by_bus[i]:
                    gr = gen[g]
                    lo = max(gr["p_lower"], min(gr["p_samples"]))
                    hi = min(gr["p_upper"], max(gr["p_samples"]))
                    plimits[g] = ((lo, hi) if lo <= hi
                                  else (gr["p_lower"], gr["p_upper"]))
                pg0.update(_dispatch(p_target[i], plimits))

            qlimits = {}
            vdiff0 = base["v_start"][i] - vs[i] if emergency else 0.0
            for g in by_bus[i]:
                lo, hi = gen[g]["q_lower"], gen[g]["q_upper"]
                qlimits[g] = (hi, hi) if vdiff0 > 0.0 else (
                    (lo, lo) if vdiff0 < 0.0 else (lo, hi))
            b0 = _clip(0.0, r["b_CS_lower"], r["b_CS_upper"])
            qg0.update(_dispatch(q_target[i] - b0 * v20, qlimits))
            if v20:
                b0 = _clip((q_target[i] - sum(qg0[g] for g in by_bus[i])) / v20,
                           r["b_CS_lower"], r["b_CS_upper"])
            shunt_start[i] = b0

        gvars = {}
        response = free(0.0) if emergency else None
        for g in active_g:
            gr = gen[g]
            i = gen_bus[g]
            pl, pu = gr["p_lower"], gr["p_upper"]
            ql, qu = gr["q_lower"], gr["q_upper"]
            p = var(pg0[g], pl, pu)
            q = var(qg0[g], ql, qu)
            row = {"p": p, "q": q}
            gvars[g] = row
            if emergency:
                pre = base["generators"][g]["p"]
                if g in participating:
                    alpha = gr["alpha"]
                    residual = pre + alpha * response - p
                    row["active_response_residual"] = residual
                    span = pu - pl if alpha == 0.0 else GRB.INFINITY
                    signed_complementarity(p, pl, pu, residual, 0.0, -span, span)
                else:
                    m.addConstr(p == pre)
                vres = base["buses"][i]["v"] - bv[i]["v"]
                row["reactive_response_residual"] = vres
                vlo, vhi = vlim[i]
                signed_complementarity(
                    q, ql, qu, vres, base["v_start"][i] - vs[i],
                    bd[i]["v_lower"] - vhi, bd[i]["v_upper"] - vlo)
            else:
                xs, ys = gr["p_samples"], gr["c_samples"]
                w0 = _start_weights(xs, pg0[g])
                weights = [var(w, 0.0, 1.0) for w in w0]
                c0 = sum(w * y for w, y in zip(w0, ys))
                cost = var(c0, min(ys), max(ys))
                m.addConstr(gp.quicksum(weights) == 1.0)
                m.addConstr(p == gp.quicksum(w * x for w, x in zip(weights, xs)))
                m.addConstr(cost == gp.quicksum(w * y for w, y in zip(weights, ys)))
                row["cost"] = cost
                row["cost_weights"] = list(zip(sets["H_g"][g], weights))

        for i in buses:
            r = bd[i]
            b0 = shunt_start[i]
            b = var(b0, r["b_CS_lower"], r["b_CS_upper"])
            bv[i]["b_CS"] = b
            pres0 = sum(pg0[g] for g in by_bus[i]) - p_target[i]
            qres0 = sum(qg0[g] for g in by_bus[i]) + b0 * vs[i] ** 2 - q_target[i]
            balances = {}
            for label, seed in (("P+", pres0), ("P-", -pres0),
                                ("Q+", qres0), ("Q-", -qres0)):
                balances[label] = slack(label[0], cap_bus[i][label], max(0.0, seed))
            bv[i]["slack"] = balances
            v2 = bv[i]["v2"]
            m.addConstr(
                gp.quicksum(gvars[g]["p"] for g in by_bus[i])
                - r["p_load"] - r["G_FS"] * v2 - gp.quicksum(outgoing_p[i])
                == balances["P+"]["total"] - balances["P-"]["total"])
            m.addQConstr(
                gp.quicksum(gvars[g]["q"] for g in by_bus[i]) - r["q_load"]
                + (r["B_FS"] + b) * v2 - gp.quicksum(outgoing_q[i])
                == balances["Q+"]["total"] - balances["Q-"]["total"])

        # Store the unweighted penalty in units of the first P segment price.
        penalty = var(penalty_start)
        m.addConstr(penalty == gp.quicksum(priced_terms))
        return {"buses": bv, "generators": gvars, "branches": branch_vars,
                "participating": participating, "Delta": response,
                "penalty": penalty, "p_start": pg0, "v_start": vs}

    base = scenario(None)
    cases = {k: scenario(k, base) for k in contingencies}
    m.setObjective(
        gp.quicksum(g["cost"] for g in base["generators"].values())
        + scale * delta * base["penalty"]
        + (scale * (1.0 - delta) / len(contingencies))
        * gp.quicksum(cases[k]["penalty"] for k in contingencies),
        GRB.MINIMIZE)
    m.update()
    if starts:
        variables, values = zip(*starts)
        m.setAttr("Start", list(variables), list(values))

    return m, {"base": base, "contingencies": cases, "reference_bus": ref,
               "segments": segments, "scale": scale, "original_g": original_g,
               "original_branches": original, "delta": delta}


def extract_solution(model, context, data):
    if model.SolCount == 0:
        return {"objective_value": None}

    def slack_values(record):
        return {"total": float(record["total"].X),
                "segments": [float(x.X) for x in record["segments"]]}

    def read_case(record, k=None):
        bus_values = {}
        gen_values = {}
        branch_values = {}
        for i, row in record["buses"].items():
            v = float(row["v"].X)
            real, imag = float(row["real"].X), float(row["imag"].X)
            if (k is None and i == context["reference_bus"]) or v == 0.0:
                angle = 0.0
            elif v < 0.0:
                angle = math.atan2(-imag, -real)
            else:
                angle = math.atan2(imag, real)
            bus_values[i] = {
                "v": v, "theta": angle, "b_CS": float(row["b_CS"].X),
                "slack": {name: slack_values(s) for name, s in row["slack"].items()}
            }
        for g in context["original_g"]:
            row = record["generators"].get(g)
            if row is None:
                gen_values[g] = {"in_service": False, "p": 0.0, "q": 0.0}
                continue
            result = {"in_service": True, "p": float(row["p"].X), "q": float(row["q"].X)}
            if k is None:
                result["cost"] = float(row["cost"].X)
                result["cost_weights"] = {str(h): float(w.X) for h, w in row["cost_weights"]}
            else:
                result["participates_in_active_response"] = g in record["participating"]
                for key in ("active_response_residual", "reactive_response_residual"):
                    if key in row:
                        result[key] = float(row[key].getValue())
            gen_values[g] = result
        for typ, all_ids in context["original_branches"].items():
            table = {}
            for j in all_ids:
                row = record["branches"][typ].get(j)
                running = row is not None and "flow" in row
                result = {"in_service": running}
                if running:
                    result.update({name: float(x.X) for name, x in row["flow"].items()})
                if row is not None:
                    result["slack"] = slack_values(row["slack"])
                table[j] = result
            branch_values[typ + "s"] = table
        result = {"buses": bus_values, "generators": gen_values,
                  "penalty_cost": context["scale"] * float(record["penalty"].X)}
        result.update(branch_values)
        if k is not None:
            result["Delta"] = float(record["Delta"].X)
            result["affected_areas"] = list(data["derived"]["sets"]["A_k"][k])
        return result

    base = read_case(context["base"])
    cases = {k: read_case(record, k) for k, record in context["contingencies"].items()}
    return {
        "objective_value": float(model.ObjVal),
        "reference_bus": context["reference_bus"],
        "sbase": data["system"]["sbase"],
        "segments": list(context["segments"]),
        "delta": context["delta"],
        "contingency_count": len(cases),
        "base": base,
        "contingencies": cases,
    }