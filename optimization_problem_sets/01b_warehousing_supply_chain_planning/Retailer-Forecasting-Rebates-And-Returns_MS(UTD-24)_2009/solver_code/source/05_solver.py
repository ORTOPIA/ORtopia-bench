import argparse
import json
from decimal import Context, Decimal
from fractions import Fraction as Q
from pathlib import Path


class Unsupported(Exception):
    pass


def require(condition, message):
    if not condition:
        raise ValueError(message)


def number(x):
    require(type(x) in (int, Q), 'expected a finite JSON number')
    return Q(x)


def bad_constant(token):
    raise ValueError('invalid JSON number ' + token)


def rational_json(x):
    if isinstance(x, Q):
        return x.numerator if x.denominator == 1 else str(x)
    raise TypeError(type(x).__name__)


def sales(dist, q):
    if q == 0:
        return Q(0)
    return sum(w * min(x, q) for x, w in zip(dist['support'], dist['probabilities']))


def mean(dist):
    if dist['kind'] == 'exponential':
        return 1 / dist['rate']
    return sales(dist, dist['support'][-1])


def read_law(raw):
    kind = raw['kind']
    if kind == 'exponential':
        require(set(raw) == {'kind', 'rate'}, 'exponential fields')
        rate = number(raw['rate'])
        require(rate > 0, 'nonpositive rate')
        law = {'kind': kind, 'rate': rate}
        return law, law.copy()
    if kind != 'finite_discrete':
        raise Unsupported('unsupported exact law encoding')
    require(set(raw) == {'kind', 'support', 'probabilities'}, 'discrete fields')
    require(isinstance(raw['support'], list) and isinstance(raw['probabilities'], list), 'expected arrays')
    x = [number(v) for v in raw['support']]
    w = [number(v) for v in raw['probabilities']]
    require(len(x) == len(w) and x and x[0] >= 0 and x == sorted(set(x)), 'invalid support')
    require(min(w) > 0 and sum(w) == 1, 'invalid probabilities')
    law = {'kind': kind, 'support': x, 'probabilities': w}
    knots = sorted({Q(0), *x, x[-1] + 1})
    return law, {'kind': 'pwl', 'x': knots, 'y': [sales(law, v) for v in knots]}


def exponential_tail_at_least(z, s):
    # exp(-z) >= s iff z <= ln(denominator(s)) - ln(numerator(s)).
    if z == 0 or s == 0:
        return True
    if s == 1:
        return False
    for digits in (40, 100, 250, 600):
        ctx = Context(prec=digits)
        def log_interval(n):
            if n == 1:
                return Q(0), Q(0)
            v = ctx.ln(Decimal(n))
            return Q(ctx.next_minus(v)), Q(ctx.next_plus(v))
        dl, du = log_interval(s.denominator)
        nl, nu = log_interval(s.numerator)
        if z <= dl - nu:
            return True
        if z > du - nl:
            return False
    raise Unsupported('mixed-law dominance comparison unresolved at available precision')


def order_check(h, l):
    if h['kind'] == l['kind'] == 'finite_discrete':
        changes = {}
        for sign, dist in ((1, l), (-1, h)):
            for x, w in zip(dist['support'], dist['probabilities']):
                changes[x] = changes.get(x, 0) + sign * w
        difference = 0
        for x in sorted(changes):
            difference += changes[x]
            require(difference >= 0, 'F_H exceeds F_L')
    elif h['kind'] == l['kind'] == 'exponential':
        require(h['rate'] <= l['rate'], 'reversed exponential rates')
    elif h['kind'] == 'finite_discrete':
        raise ValueError('F_H reaches one at a finite point while F_L is below one')
    else:
        # At each L jump its left limit is the harder inequality. Beyond its last jump F_L=1.
        survival = Q(1)
        for x, w in zip(l['support'], l['probabilities']):
            require(exponential_tail_at_least(h['rate'] * x, survival), 'mixed-law dominance fails')
            survival -= w


def same_tree(actual, expected):
    if isinstance(expected, dict):
        return isinstance(actual, dict) and set(actual) == set(expected) and all(same_tree(actual[k], v) for k, v in expected.items())
    if isinstance(expected, list):
        return isinstance(actual, list) and len(actual) == len(expected) and all(same_tree(x, y) for x, y in zip(actual, expected))
    if type(expected) in (int, Q):
        return type(actual) in (int, Q) and actual == expected
    return actual == expected


def read_model(data):
    p, c, k, a = (number(data[key]) for key in ('p', 'c', 'k', 'lambda'))
    require(0 <= a <= 1 and number(data['reservation_profit']) == 0, 'probability or reservation payoff')
    require(set(data['demand']) == {'H', 'L'}, 'two conditional demands required')
    h, gh = read_law(data['demand']['H'])
    l, gl = read_law(data['demand']['L'])
    expected = {'F_N': {'kind': 'mixture', 'components': ['H', 'L'], 'weights': [a, 1 - a]}, 'expected_sales': {'H': gh, 'L': gl}}
    require(same_tree(data['derived'], expected), 'inconsistent derived data')
    order_check(h, l)
    return p, c, k, a, h, l


def audit(model, actions):
    p, c, k, a, h, l = model
    b = 1 - a
    pay, quantities, manufacturer = {}, {}, {}
    for label, contract in actions.items():
        q, r, t = (contract[name] for name in ('q', 'r', 't'))
        require(min(q, r, t) >= 0, 'candidate outside contract domain')
        mh, ml = sales(h, q), sales(l, q)
        quantities[label] = {'H': mh, 'L': ml, 'N': a * mh + b * ml}
        pay[label] = {s: (p + r) * m - t for s, m in quantities[label].items()}
        require(pay[label]['N'] == a * pay[label]['H'] + b * pay[label]['L'], 'mixture identity')
        manufacturer[label] = t - c * q - r * quantities[label][label]
    details = {'sales_by_contract_then_state': quantities, 'payoffs_by_contract_then_state': pay}
    if 'N' in actions:
        v = pay['N']
        accepted = {s: max(0, v[s]) for s in ('H', 'L')}
        residual = {'IC': v['N'] - a * accepted['H'] - b * accepted['L'] + k, 'IR': v['N']}
        details['post_signal_accept_or_reject'] = accepted
        obj = manufacturer['N']
    else:
        high, low = pay['H'], pay['L']
        net = a * high['H'] + b * low['L'] - k
        residual = {'IC1': high['H'] - low['H'], 'IC2': low['L'] - high['L'],
                    'IR1': high['H'], 'IR2': low['L'], 'IC3': net - high['N'],
                    'IC4': net - low['N'], 'IR3': net}
        details['net_forecasting_payoff'] = net
        obj = a * manufacturer['H'] + b * manufacturer['L']
    require(min(residual.values()) >= 0, 'candidate failed original constraints')
    details['residuals'] = residual
    details['tolerance'] = 0
    try:
        details['residuals_float_display'] = {key: float(v) for key, v in residual.items()}
    except OverflowError:
        pass
    return obj, details


def triple(q=0, r=0, t=0):
    return {'q': q, 'r': r, 't': t}


def record(bound):
    return {'status': 'unresolved', 'termination': 'bounds_only', 'feasibility': 'undetermined',
            'incumbent': None, 'global_upper_bound': bound, 'actions': None, 'certificate': {}}


def offer(rec, model, actions):
    obj, details = audit(model, actions)
    if rec['incumbent'] is None or obj >= rec['incumbent']:
        rec.update(feasibility='feasible', incumbent=obj, actions=actions)
        rec['certificate']['primal'] = details


def infeasible(rec, reason):
    rec.update(status='infeasible', feasibility='infeasible', termination='infeasibility_proof', global_upper_bound=None)
    rec['certificate']['contradiction'] = reason


def unbounded(rec, reason):
    rec.update(status='unbounded', feasibility='feasible', termination='improving_ray', global_upper_bound=None)
    rec['certificate']['ray'] = reason


def finalize(rec):
    if rec['status'] != 'unresolved':
        return
    incumbent, upper = rec['incumbent'], rec['global_upper_bound']
    if incumbent is not None and upper is not None:
        require(incumbent <= upper, 'incumbent exceeds upper bound')
        if incumbent == upper:
            rec.update(status='optimal', termination='exact_bound_attained')


def finite_optimize(model, knots, nrec, frec):
    p, c, k, a, h, l = model
    b = 1 - a
    table = {x: (sales(h, x), sales(l, x)) for x in knots}
    def gamma(x):
        mh, ml = table[x]
        return a * b * p * (mh - ml)
    if k >= 0 and p >= 0:
        candidates = set(knots)
        for left, right in zip(knots, knots[1:]):
            gl, gr = gamma(left), gamma(right)
            if gl < k < gr:
                candidates.add(left + (right - left) * (k - gl) / (gr - gl))
        rows = []
        for q in sorted(candidates):
            mh, ml = table[q] if q in table else (sales(h, q), sales(l, q))
            prior_revenue = p * (a * mh + b * ml)
            t = min(prior_revenue, p * ml + k / b) if b else prior_revenue
            rows.append((q, t - c * q))
        best_q, upper = max(rows, key=lambda row: row[1])
        nrec['global_upper_bound'] = upper
        nrec['certificate']['quantity_bounds'] = {'columns': ['q', 'N_pointwise_upper'], 'rows': rows, 'tail_slope': -c}
        offer(nrec, model, {'N': triple(best_q, 0, upper + c * best_q)})
    if frec['status'] == 'infeasible' or p < 0:
        return
    if a == 0 or b == 0 or h == l:
        # Reaching here implies k <= 0 for these zero-information cases.
        state = 0 if a == 1 else 1
        q = max(knots, key=lambda x: p * table[x][state] - c * x)
        contract = triple(q, 0, p * table[q][state])
        actions = {'H': contract, 'L': triple() if a == 1 else contract}
        frec['global_upper_bound'] = p * table[q][state] - c * q
        frec['certificate']['bound_method'] = 'Interim IR bounds profit by integrated surplus under the active law. Its affine pieces attain a maximum at a knot.'
        offer(frec, model, actions)
        return
    rows = [(q, p * mh - c * q, p * ml - a * p * mh - b * c * q) for q, (mh, ml) in table.items()]
    qh, high, _ = max(rows, key=lambda row: (row[1], row[0]))
    ql, _, low = max(rows, key=lambda row: (row[2], -row[0]))
    K = max(0, k)
    upper = a * high + low - K
    frec['global_upper_bound'] = min(frec['global_upper_bound'], upper)
    frec['certificate']['separable_bound'] = {'columns': ['q', 'high_surplus', 'low_adjusted_surplus'],
        'rows': rows, 'tail_slopes': [-c, -b * c], 'high_max': high, 'low_max': low, 'deduction': K, 'bound': upper}
    ah, bh = table[qh]
    al, bl = table[ql]
    gap, g = ah - bh, p * (al - bl)
    required = g + K / (a * b)
    if gap == 0 and required > 0:
        frec['certificate']['attainment_issue'] = 'A positive incentive spread is needed at the chosen high-surplus maximizer.'
        return
    r = max(0, required / gap - p) if gap else 0
    offer(frec, model, {'H': triple(qh, r, (p + r) * ah - g - K / a), 'L': triple(ql, 0, p * bl)})


def regimes(model):
    p, c, k, a, h, l = model
    b = 1 - a
    finite = h['kind'] == l['kind'] == 'finite_discrete'
    cap = max(p, 0) * (a * mean(h) + b * mean(l))
    nrec = record(cap if c >= 0 else None)
    frec = record(cap - max(k, 0) if c >= 0 else None)
    if c >= 0:
        for rec in (nrec, frec):
            rec['certificate']['initial_bound'] = rec['global_upper_bound']
            rec['certificate']['initial_bound_basis'] = 'Sales do not exceed conditional mean demand. Production costs are nonnegative. IR bounds truthful rent below by zero in N and by max(0,k) before cost in F.'
    if k < 0:
        infeasible(nrec, 'The average of positive parts is at least the unconditional payoff, contradicting IC at k<0.')
    else:
        offer(nrec, model, {'N': triple()})
        if c < 0:
            unbounded(nrec, 'Take q to infinity, r=max(0,-p), t=0. All interim payoffs are nonnegative and sales are bounded in expectation.')
    if k > 0 and (a == 0 or b == 0 or h == l):
        if a == 0:
            reason = 'IC4 requires R(L,L)-k >= R(L,L).'
        elif b == 0:
            reason = 'IC3 requires R(H,H)-k >= R(H,H).'
        else:
            reason = 'Prior and interim payoffs agree on each offer. IC3 and IC4 require their weighted average minus k to dominate both.'
        infeasible(frec, reason)
    elif k <= 0:
        offer(frec, model, {'H': triple(), 'L': triple()})
        if c < 0:
            unbounded(frec, 'Offer identical triples with q increasing, r=max(0,-p), t=0. All interim payoffs are nonnegative, and k<=0 makes prior deviations unprofitable.')
    elif finite:
        q = max(h['support'][-1], l['support'][-1])
        mh, ml = sales(h, q), sales(l, q)
        require(mh > ml, 'distinct ordered laws must have different means')
        r = max(0, k / (a * b * (mh - ml)) - p)
        offer(frec, model, {'H': triple(q, r, (p + r) * mh - k / a), 'L': triple()})
        if c < 0:
            unbounded(frec, 'Increase only the high order above the largest atom of both laws in the certified menu. Sales and payoffs stay constant and profit grows at rate -lambda*c.')
    else:
        frec['feasibility'] = 'feasible'
        frec['certificate']['existence'] = 'Distinct ordered laws have d(q)>0 at some finite q. Offer a zero low contract and at that q set r=max(0,k/(lambda*(1-lambda)*d(q))-p), t=(p+r)*m_H(q)-k/lambda.'
    if finite and c >= 0:
        knots = sorted({Q(0), *h['support'], *l['support']})
        finite_optimize(model, knots, nrec, frec)
    elif not finite:
        for rec in (nrec, frec):
            if rec['status'] == 'unresolved':
                rec['certificate']['scope'] = 'The exact breakpoint optimizer covers finite-discrete pairs. The bound here uses the original distribution means.'
    finalize(nrec)
    finalize(frec)
    return {'N': nrec, 'F': frec}


def compare(result):
    n, f = result['N'], result['F']
    if 'unbounded' in (n['status'], f['status']):
        return 'unbounded', None
    if n['status'] == f['status'] == 'infeasible':
        return 'infeasible', None
    if n['status'] == 'optimal':
        if f['status'] == 'infeasible' or (f['global_upper_bound'] is not None and f['global_upper_bound'] <= n['incumbent']):
            return 'optimal', 'N'
    if f['status'] == 'optimal':
        if n['status'] == 'infeasible' or (n['global_upper_bound'] is not None and f['incumbent'] > n['global_upper_bound']):
            return 'optimal', 'F'
    return 'unresolved_comparison', None


def sales_grid(data,q,state):
    from fractions import Fraction as F
    q=F(q);first=data["demand"][state]["first"];n=data["demand"][state]["count"]
    k=max(0,min(n,int(q//1)-first+1))
    return (F(k*(2*first+k-1),2)+(n-k)*q)/n


def grid_contract_values(d,actions):
    from fractions import Fraction as F
    p,c,k,a=map(lambda f:F(str(d[f])),("p","c","k","lambda"));b=1-a
    pays={};profit={}
    for label,term in actions.items():
        q,r,t=[F(term[key]) for key in ("q","r","t")]
        if min(q,r,t)<0:raise ValueError("Negative contractual quantity, rebate or transfer")
        h,l=sales_grid(d,q,"H"),sales_grid(d,q,"L")
        qty={"H":h,"L":l,"N":a*h+b*l};pays[label]={key:(p+r)*y-t for key,y in qty.items()}
        profit[label]=t-c*q-r*qty[label]
    if set(actions)=={"N"}:
        v=pays["N"];rows=[v["N"]-a*max(0,v["H"])-b*max(0,v["L"])+k,v["N"]];obj=profit["N"]
    elif set(actions)=={"H","L"}:
        h,l=pays["H"],pays["L"];net=a*h["H"]+b*l["L"]-k
        rows=[h["H"]-l["H"],l["L"]-h["L"],h["H"],l["L"],net-h["N"],net-l["N"],net]
        obj=a*profit["H"]+b*profit["L"]
    else:raise ValueError("Unknown contract regime")
    if min(rows)<0:raise ValueError("Incentive or participation violation")
    return obj


def grid_argmax(fun,high):
    lo=0;hi=high
    while lo<hi:
        m=(lo+hi)//2
        if fun(m+1)>fun(m):lo=m+1
        else:hi=m
    return lo


def encode_contract_sales(d,actions):
    import numpy as np,base64,zlib
    from fractions import Fraction
    chunks=[]
    for label in sorted(actions):
        q=float(Fraction(actions[label]["q"]))
        for key in ("H","L"):
            start=d["demand"][key]["first"];n=d["demand"][key]["count"]
            chunks.append(np.minimum(q,np.arange(start,start+n,dtype="<f8")).astype("<f8"))
    return base64.b64encode(zlib.compress(b"".join(x.tobytes() for x in chunks),6)).decode("ascii")


def grid_optimum(d):
    from fractions import Fraction as F
    p,c,k,a=map(lambda f:F(str(d[f])),("p","c","k","lambda"));b=1-a
    lo,hi=d["demand"]["L"],d["demand"]["H"]
    last=hi["first"]+hi["count"]-1;end_low=lo["first"]+lo["count"]-1
    if not 0<a<1 or not 0<c<p or end_low>=hi["first"]:raise ValueError("Separated forecasting signals required")
    def e(q):return sales_grid(d,q,"H"),sales_grid(d,q,"L")
    def gamma(q):
        h,l=e(q);return a*b*p*(h-l)
    def nonforecast(q):
        h,l=e(q);return min(p*(a*h+b*l),p*l+k/b)-c*q
    # Only the crossing of the two concave envelopes between adjacent atoms
    # can add a noninteger maximizer to the original knot enumeration.
    qn=grid_argmax(nonforecast,last);candidates=[F(qn)]
    if gamma(0)<k<gamma(last):
        u,v=0,last
        while v-u>1:
            m=(u+v)//2
            if gamma(m)<k:u=m
            else:v=m
        candidates.append(F(u)+(k-gamma(u))/(gamma(v)-gamma(u)))
    qn=max(candidates,key=nonforecast);nobj=nonforecast(qn)
    nterms={"N":{"q":str(qn),"r":"0","t":str(nobj+c*qn)}}
    def high(q):return p*sales_grid(d,q,"H")-c*q
    def low(q):
        h,l=e(q);return p*l-a*p*h-b*c*q
    qh=grid_argmax(high,last);ql=grid_argmax(low,end_low)
    # Beyond the last low atom, the low envelope has strictly negative slope.
    fbound=a*high(qh)+low(ql)-k;ah,bh=e(qh);al,bl=e(ql);g=p*(al-bl)
    rebate=max(0,(g+k/(a*b))/(ah-bh)-p)
    fterms={"H":{"q":str(qh),"r":str(rebate),"t":str((p+rebate)*ah-g-k/a)},
            "L":{"q":str(ql),"r":"0","t":str(p*bl)}}
    if grid_contract_values(d,nterms)!=nobj:raise ValueError("No-forecast bound")
    try:fobj=grid_contract_values(d,fterms)
    except ValueError:fobj=None
    if fbound>nobj and fobj!=fbound:raise ValueError("Incomplete comparison of the source regimes")
    actions,objective=(fterms,fobj) if fobj is not None and fobj>nobj else (nterms,nobj)
    return dict(instance_id=d["instance_id"],status="OPTIMAL",objective=float(objective),selected_regime="N" if "N" in actions else "F",
                actions=actions,realized_sales=encode_contract_sales(d,actions),certificate={"objective_exact":str(objective),
                "no_forecast_upper":str(nobj),"forecast_upper":str(fbound),"method":"Exact rational integration of both finite laws and original piecewise-linear surplus maxima."})


def grid_sales_check(d,result):
    import base64,json,math,zlib
    import numpy as np
    from fractions import Fraction as F
    try:
        s=result.get("decisions",result.get("decision_variables",result.get("solution",result)))
        actions=s["actions"];obj=grid_contract_values(d,actions)
        n=sum(x["count"] for x in d["demand"].values())*len(actions)
        infl=zlib.decompressobj();raw=infl.decompress(base64.b64decode(s["realized_sales"],validate=True),8*n+1)
        if len(raw)!=8*n or not infl.eof or infl.unused_data or infl.unconsumed_tail:return False
        data=np.frombuffer(raw,dtype="<f8");i=0
        for label in sorted(actions):
            q=float(F(actions[label]["q"]))
            for typ in ("H","L"):
                start=d["demand"][typ]["first"];width=d["demand"][typ]["count"]
                expected=np.minimum(q,np.arange(start,start+width,dtype=float))
                if not np.allclose(data[i:i+width],expected,rtol=0,atol=1e-8):return False
                i+=width
        stated=s.get("objective",result.get("objective"))
        return stated is None or math.isclose(float(obj),float(stated),rel_tol=0,abs_tol=1e-7)
    except (ValueError,TypeError,KeyError,OverflowError,zlib.error):return False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--time-limit',type=float,default=3600)
    args = parser.parse_args()
    if not 0<args.time_limit<=3600:parser.error('time limit must be in (0,3600]')
    ident = None
    try:
        data = json.loads(args.instance.read_text(encoding='utf-8'), parse_float=Q, parse_constant=bad_constant)
        require(isinstance(data, dict), 'expected an instance object')
        ident = data.get('instance_id')
        if ident is None and isinstance(data.get('metadata'), dict):
            ident = data['metadata'].get('instance_id')
        require(isinstance(ident, str) and ident, 'expected instance_id')
        if data.get('grid_sales_layout')=='original-finite-demand-sales-v1':
            answer=grid_optimum(data)
            args.output.write_text(json.dumps(answer,separators=(',',':'),allow_nan=False),encoding='utf8')
            return
        model = read_model(data)
    except (ValueError, TypeError, KeyError, Unsupported) as exc:
        status = 'unsupported_or_uncertified_input' if isinstance(exc, Unsupported) else 'invalid_input'
        answer = {'instance_id': ident, 'status': status, 'actions': None, 'certificate': {'reason': str(exc)}}
    else:
        result = regimes(model)
        status, winner = compare(result)
        answer = {'instance_id': ident, 'status': status, 'selected_regime': winner,
                  'objective': result[winner]['incumbent'] if winner else None,
                  'actions': result[winner]['actions'] if winner else None, 'regimes': result,
                  'certificate': {'arithmetic': 'exact rational for finite laws',
                                  'comparison': 'Choose F for a certified strict improvement. Choose N at equality.'}}
    args.output.write_text(json.dumps(answer, default=rational_json, allow_nan=False, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
