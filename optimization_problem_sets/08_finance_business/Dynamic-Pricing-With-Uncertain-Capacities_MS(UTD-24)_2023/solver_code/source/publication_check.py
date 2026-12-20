"""Run the independent mathematical verifier for a submitted certificate."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def check(instance_path, solution_path):
    instance = read_exact(instance_path)
    if instance.get('model_variant') == 'finite_price_actions_v1':
        return verify(instance, read_exact(solution_path))
    with tempfile.TemporaryDirectory() as temp:
        report = Path(temp) / 'verification.json'
        run = subprocess.run(
            [sys.executable, '-B', str(Path(__file__).with_name('check_feasibility.py')),
             '--instance', str(Path(instance_path).resolve()), '--solution', str(Path(solution_path).resolve()),
             '--output', str(report)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
             encoding='utf-8', errors='replace', check=False)
        if report.is_file():
            result = json.loads(report.read_bytes())
            return {**result, 'passed': run.returncode == 0 and result.get('passed') is True}
        lines = run.stderr.strip().splitlines()
        return {'passed': False, 'error': lines[-1][:400] if lines else 'Verifier produced no report'}

def mixture(instance,time_limit):
    from fractions import Fraction as F
    import gurobipy as gp
    import numpy as np
    from scipy.sparse import diags,coo_matrix,vstack
    a=F(instance['alpha']);n=instance['quote_intervals'];t=float(a)
    edges=t+(1-t)*np.arange(n+1,dtype=float)/n
    c=edges[:-1]*edges[1:]
    # Scale native masses by n, keeping the smallest economically active
    # probabilities well above the optimizer feasibility tolerance.
    mat=diags(np.r_[c,c,1.0],format='csr')
    cols=np.arange(2*n+1)
    eq=coo_matrix((np.r_[np.ones(2*n),n],(np.r_[np.zeros(n,dtype=int),np.ones(n+1,dtype=int)],cols)),shape=(2,2*n+1)).tocsr()
    matrix=vstack((mat,eq),format='csr')
    rhs=np.r_[np.full(n,t),np.full(n,t*(1-t)),t,n,n]
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.start()
        with gp.Model(env=env) as model:
            model.Params.TimeLimit=time_limit;model.Params.Threads=1;model.Params.SoftMemLimit=2.5;model.Params.Method=1
            x=model.addMVar(2*n+1,lb=0)
            model.addMConstr(matrix,x,'=',rhs)
            del matrix,mat,eq
            model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise ValueError('continuous mixed strategy mass LP status '+str(model.Status))
            u,d=a.numerator,a.denominator
            nums=[u*d*n,u*(d-u)*n]
            vals=x.X
            for side,coef in enumerate(nums):
                want=coef/(edges[:-1]*edges[1:]*(d*n)**2)
                if np.max(abs(vals[side*n:(side+1)*n]-n*want))>2e-7:raise ValueError('native masses contradict rational equilibrium')
            native={'variables':model.NumVars,'constraints':model.NumConstrs,'nonzeros':model.NumNZs,'status':'OPTIMAL','seconds':model.Runtime}
    return {'posterior':str(a),'intervals':n,'within_interval_law':'normalized reciprocal-square density',
            'mass_encoding':'integer_numerator_over_adjacent_integer_price_endpoints','initial_integer_price':u*n,'price_step':d-u,
            'first_winner_mass_numerator':nums[0],'nonseller_mass_numerator':nums[1],'nonseller_reservation_atom':str(a),'native':native}

def verify_mixture(data,rec,checks):
    from fractions import Fraction as F
    a=F(data['alpha']);u,d=a.numerator,a.denominator;n=data['quote_intervals']
    def need(ok,msg):
        if not ok:raise ValueError(msg)
    need(type(n) is int and 1<=n<=2500000 and rec['intervals']==n,'number of priced supports')
    need(F(rec['posterior'])==a and F(rec['nonseller_reservation_atom'])==a and rec['within_interval_law']=='normalized reciprocal-square density','posterior/atom/density')
    need(rec['initial_integer_price']==u*n and rec['price_step']==d-u,'price interval endpoints')
    fmt=rec['mass_encoding']
    if fmt=='integer_numerator_over_adjacent_integer_price_endpoints':
        from itertools import repeat
        s=repeat(rec['first_winner_mass_numerator'],n);b=repeat(rec['nonseller_mass_numerator'],n)
    else:
        need(fmt=='numerator_vectors_over_adjacent_integer_price_endpoints','unsupported mass encoding')
        s=rec['first_winner_mass_numerators'];b=rec['nonseller_mass_numerators']
        need(len(s)==len(b)==n,'mass vector length')
    # At price p with posterior t, N earns p*(t+(1-t)*survival_S(p));
    # S earns p*survival_N(p). Difference endpoint equations determine each
    # interval mass, then 1/p^2 gives those same identities throughout.
    left=u*n
    for i,(ps,pn) in enumerate(zip(s,b,strict=True)):
        right=left+(d-u)
        need(type(ps) is int and type(pn) is int and ps>0 and pn>0,'nonpositive probability')
        need(ps*(d-u)==u*d*n*(right-left) and pn==u*n*(right-left),'interval violates a rival best response')
        left=right
    need(left==d*n,'reservation price boundary')
    # The exact telescope sum_i step/(L_i L_{i+1})=1/L_0-1/L_n.
    full=F(1,u*n)-F(1,d*n)
    need(F(u*d*n,d-u)*full==1 and F(u*n)*full+a==1,'mass conservation')
    need(rec['native']['variables']==2*n+1 and rec['native']['constraints']==2*n+3 and rec['native']['status']=='OPTIMAL','mass LP dimensions')
    checks.append({'joint_price_mixture':'continuation price mass for every interval of either company; all continuous deviations retain the verified payoff bound','positive_mass_coordinates':2*n,'nonseller_atom':str(a),'global_max_unilateral_gain':0})




"""Exact finite-price extension of the P0496 two-period Bayesian pricing game."""

import argparse
from decimal import Decimal
from fractions import Fraction
import json
from pathlib import Path


VARIANT = "finite_price_actions_v1"
HALF = Fraction(1, 2)
FIRMS = ("1", "2")
TYPES = ("c", "u")


def exact(value):
    if type(value) in (int, Fraction, Decimal):
        return Fraction(value)
    if isinstance(value, dict) and value.keys() == {"numerator", "denominator"}:
        n, d = value["numerator"], value["denominator"]
        if type(n) == int and type(d) == int and d > 0:
            return Fraction(n, d)
    raise ValueError("Expected an exact rational number")


def encode(value):
    if not isinstance(value, Fraction):
        raise TypeError(type(value).__name__)
    if value.denominator == 1:
        return value.numerator
    return {"numerator": value.numerator, "denominator": value.denominator}


def read_exact(path):
    def pairs(items):
        out = {}
        for key, value in items:
            if key in out:
                raise ValueError(f"Duplicate JSON member: {key}")
            out[key] = value
        return out

    def invalid(value):
        raise ValueError(f"Invalid JSON number: {value}")

    return json.loads(Path(path).read_bytes(), parse_float=Fraction,
                      parse_constant=invalid, object_pairs_hook=pairs)


def write_exact(path, value):
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, default=encode, separators=(",", ":"), allow_nan=False)
        stream.write("\n")


def price_domain(alpha, interior_actions):
    weights = [Fraction(2*interior_actions-2*i+1, 2*interior_actions)
               for i in range(1, interior_actions+1)]
    return [Fraction(0), alpha, *(alpha/(alpha+(1-alpha)*x) for x in weights),
            Fraction(1), Fraction(5, 4)]


def make_case(ordinal):
    alpha = Fraction(ordinal+3, 16)
    prices = price_domain(alpha, 16+2*ordinal)
    return {
        "problem_id": "P0496",
        "instance_id": f"P0496-finite-medium-{ordinal:02d}",
        "model_variant": VARIANT,
        "parent_formulation": "P0496 baseline two-period pricing",
        "alpha": float(alpha),
        "initial_capacity": {"c": 1, "u": "sufficient_for_both_periods"},
        "demand": [1, 1],
        "production_cost": 0,
        "willingness_to_pay": 1,
        "tie_winning_probability": 0.5,
        "common_price_actions": prices,
    }


def validate_game(data):
    if (data.get("model_variant") != VARIANT
            or data.get("problem_id") != "P0496"
            or not isinstance(data.get("instance_id"), str)):
        raise ValueError("Incorrect finite-price instance identity")
    if (data["initial_capacity"] != {"c": 1, "u": "sufficient_for_both_periods"}
            or data["demand"] != [1, 1] or exact(data["production_cost"]) != 0
            or exact(data["willingness_to_pay"]) != 1 or exact(data["tie_winning_probability"]) != HALF):
        raise ValueError("The original capacity, demand, valuation and tie rules are mandatory")
    alpha = exact(data["alpha"])
    prices = [exact(value) for value in data["common_price_actions"]]
    if (not 0 < alpha < 1 or len(prices) < 5 or 0 not in prices
            or alpha not in prices or 1 not in prices or prices[-1] <= 1
            or prices != sorted(set(prices))):
        raise ValueError("Invalid finite action set or capacity prior")
    return alpha, prices


def histories(prices):
    """Each feasible first-period public history, including both branches of a tie."""
    for one, p in enumerate(prices):
        for two, q in enumerate(prices):
            if min(p, q) > 1:
                yield one, two, "none"
            elif p == q:
                yield one, two, "1"
                yield one, two, "2"
            else:
                yield one, two, "1" if p < q else "2"


def pure(size, action):
    probabilities = [0]*size
    probabilities[action] = 1
    return probabilities


def construct(data):
    """Construct an exact symmetric pooling equilibrium on the generated grid."""
    alpha, prices = validate_game(data)
    k = len(prices)
    if prices != price_domain(alpha, k-4):
        raise ValueError("The closed-form solver needs the generated finite price grid")
    m = k-4
    on_path = prices.index(alpha)
    zero = pure(k, prices.index(0))
    pooling = pure(k, on_path)
    after_sale_active_seller = [0, 0, *([Fraction(1, m)]*m), 0, 0]
    after_sale_unsuccessful_firm = [0, 0, *([(1-alpha)/m]*m), alpha, 0]
    continuation = []
    for one, two, seller in histories(prices):
        quotes = (one, two)
        policies = {firm: zero for firm in FIRMS}
        if seller != "none" and quotes[int(seller)-1] == on_path:
            policies = {firm: after_sale_active_seller if firm == seller else after_sale_unsuccessful_firm
                        for firm in FIRMS}
        continuation.append({"quotes": list(quotes), "seller": seller, "policies": policies})
    solution = {
        "instance_id": data["instance_id"],
        "model_variant": VARIANT,
        "status": "EQUILIBRIUM_CERTIFIED",
        "solution_concept": "perfect_bayesian_equilibrium",
        "first_period": {firm: {kind: pooling for kind in TYPES} for firm in FIRMS},
        "rival_constrained_beliefs": {firm: [alpha if i == on_path else 0 for i in range(k)] for firm in FIRMS},
        "continuation": continuation,
        "expected_profit_per_firm": {firm: alpha*(3-alpha)/2 for firm in FIRMS},
    }
    verify(data, solution)
    return solution


def strategy(values, k):
    if not isinstance(values, list) or len(values) != k:
        raise ValueError("Every strategy must cover the entire action domain")
    result = [exact(value) for value in values]
    if min(result) < 0 or sum(result) != 1:
        raise ValueError("A strategy violates its probability simplex")
    return result


def dot(probs, values):
    return sum(p*v for p, v in zip(probs, values) if p)


def stage_two_prices(prices, rival, absent):
    """Compute every pure-price payoff from the submitted rival mixture and tie rule."""
    out = [Fraction(0)]*len(prices)
    tail = Fraction(0)
    for i in range(len(prices)-1, -1, -1):
        if prices[i] <= 1:
            out[i] = prices[i]*(absent+(1-absent)*(tail+rival[i]*HALF))
        tail += rival[i]
    return out


def verify(data, solution):
    """Exhaustive exact replay of submitted strategies, no use of closed-form prices or probabilities."""
    alpha, prices = validate_game(data)
    if (solution.get("model_variant") != VARIANT or solution.get("instance_id") != data["instance_id"]
            or solution.get("status") != "EQUILIBRIUM_CERTIFIED"
            or solution.get("solution_concept") != "perfect_bayesian_equilibrium"):
        raise ValueError("Incorrect equilibrium identity, status or scope")
    k = len(prices)
    first = solution["first_period"]
    beliefs = solution["rival_constrained_beliefs"]
    if set(first) != set(FIRMS) or set(beliefs) != set(FIRMS):
        raise ValueError("Both firms must submit strategies and beliefs")
    for firm in FIRMS:
        if set(first[firm]) != set(TYPES):
            raise ValueError("Missing first-period capacity type")
    initial = {firm: {kind: strategy(first[firm][kind], k) for kind in TYPES} for firm in FIRMS}
    theta = {}
    prior = {"c": alpha, "u": 1-alpha}
    bayes_rows = 0
    for firm, rival in (("1", "2"), ("2", "1")):
        if not isinstance(beliefs[firm], list) or len(beliefs[firm]) != k:
            raise ValueError("Every rival first-period quote needs a posterior")
        theta[firm] = [exact(value) for value in beliefs[firm]]
        for i, posterior in enumerate(theta[firm]):
            if not 0 <= posterior <= 1:
                raise ValueError("Posterior outside probability bounds")
            constrained = alpha*initial[rival]["c"][i]
            mass = constrained+(1-alpha)*initial[rival]["u"][i]
            if mass:
                if posterior*mass != constrained:
                    raise ValueError("Bayesian posterior is inconsistent with the submitted strategies")
                bayes_rows += 1

    all_histories = set(histories(prices))
    profiles = {}
    conditional_profit = {}
    comparisons = 0
    monopoly = [p if p <= 1 else 0 for p in prices]
    for entry in solution["continuation"]:
        if not isinstance(entry["quotes"], list) or len(entry["quotes"]) != 2:
            raise ValueError("History needs both first-period quotes")
        one, two = entry["quotes"]
        if type(one) != int or type(two) != int:
            raise ValueError("History quotes must be action indices")
        h = one, two, entry["seller"]
        if h not in all_histories or h in profiles or set(entry["policies"]) != set(FIRMS):
            raise ValueError(f"Illegal, repeated or incomplete public history {h}")
        profiles[h] = {firm: strategy(entry["policies"][firm], k) for firm in FIRMS}
        for firm, rival in (("1", "2"), ("2", "1")):
            own = profiles[h][firm]
            opp = profiles[h][rival]
            absent = theta[firm][h[int(rival)-1]] if h[2] == rival else Fraction(0)
            values = stage_two_prices(prices, opp, absent)
            payoff = dot(own, values)
            if any(value > payoff for value in values):
                raise ValueError(f"Profitable second-period deviation for firm {firm}, history {h}")
            comparisons += k
            conditional_profit[h, firm] = dot(own, stage_two_prices(prices, opp, Fraction(0))), dot(own, monopoly)
    if profiles.keys() != all_histories:
        raise ValueError("Missing legal continuation histories")

    expected = {}
    for firm, rival in (("1", "2"), ("2", "1")):
        expected[firm] = Fraction(0)
        for own_kind in TYPES:
            quote_payoffs = [Fraction(0)]*k
            for own_index, own_price in enumerate(prices):
                for rival_kind in TYPES:
                    for rival_index, mass in enumerate(initial[rival][rival_kind]):
                        if not mass:
                            continue
                        pair = ((own_index, rival_index) if firm == "1" else (rival_index, own_index))
                        p, q = (prices[i] for i in pair)
                        winning = ("none",) if min(p, q) > 1 else FIRMS if p == q else ("1" if p < q else "2",)
                        branch_total = 0
                        for winner in winning:
                            stage_one = own_price if winner == firm else 0
                            stage_two = 0
                            if winner != firm or own_kind == "u":
                                rival_sold_out = int(winner == rival and rival_kind == "c")
                                stage_two = conditional_profit[(*pair, winner), firm][rival_sold_out]
                            branch_total += stage_one+stage_two
                        quote_payoffs[own_index] += prior[rival_kind]*mass*branch_total/len(winning)
            attained = dot(initial[firm][own_kind], quote_payoffs)
            if any(payoff > attained for payoff in quote_payoffs):
                raise ValueError(f"Profitable first-period deviation for firm {firm}, type {own_kind}")
            comparisons += k
            expected[firm] += prior[own_kind]*attained
    claimed = solution["expected_profit_per_firm"]
    if set(claimed) != set(FIRMS) or any(exact(claimed[firm]) != expected[firm] for firm in FIRMS):
        return {"passed": False, "category": "invalid_candidate", "reason": "Incorrect ex-ante profit"}

    # Only probability coordinates of actual strategic choices and the associated
    # pure-deviation inequalities are counted. Belief bounds and normalization
    # equalities are checked but are unnecessary for this size certificate.
    policy_count = 4+2*len(profiles)
    return {
        "passed": True,
        "optimization_executed": False,
        "method": "Exact rational exhaustive finite-game beliefs and one-shot deviations",
        "public_histories": len(profiles),
        "price_actions": k,
        "distinct_policy_simplexes": policy_count,
        "bayes_equalities_checked": bayes_rows,
        "source_variables": k*policy_count,
        "source_constraints": comparisons,
        "strategy_coordinates_count_basis": "One free distribution coordinate per available quote, feasible public history and active firm, plus each first-period firm/type policy",
        "constraint_count_basis": "One full expected-payoff best-response inequality for each available unilateral pure quote at each counted policy",
        "max_deviation_gain": 0,
        "verified_components": {firm: str(profit) for firm, profit in expected.items()},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    for i in range(1, 5):
        destination = args.out / "medium" / f"I{i:03}" / "instance.json"
        destination.parent.mkdir(parents=True)
        write_exact(destination, make_case(i))
