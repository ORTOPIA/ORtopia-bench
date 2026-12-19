import argparse
import json
from fractions import Fraction as F
from math import isqrt


class OutsideCertificate(Exception):
    pass


def require(condition):
    if not condition:
        raise OutsideCertificate()


def quadratic_field(d):
    # All values of this type share the exact nonnegative rational radicand d.
    class K:
        __slots__ = ('a', 'b')

        def __init__(self, a=0, b=0):
            self.a = F(a)
            self.b = F(b)

        def lift(self, x):
            return x if isinstance(x, K) else K(x)

        def __add__(self, x):
            x = self.lift(x)
            return K(self.a + x.a, self.b + x.b)

        __radd__ = __add__

        def __neg__(self):
            return K(-self.a, -self.b)

        def __sub__(self, x):
            return self + (-self.lift(x))

        def __rsub__(self, x):
            return -self + x

        def __mul__(self, x):
            x = self.lift(x)
            return K(self.a*x.a + d*self.b*x.b, self.a*x.b + self.b*x.a)

        __rmul__ = __mul__

        def __truediv__(self, x):
            x = self.lift(x)
            norm = x.a*x.a - d*x.b*x.b
            return K((self.a*x.a - d*self.b*x.b)/norm, (self.b*x.a - self.a*x.b)/norm)

        def __rtruediv__(self, x):
            return self.lift(x) / self

        def sign(self):
            sa = (self.a > 0) - (self.a < 0)
            sb = (self.b > 0) - (self.b < 0)
            if not sb or not d:
                return sa
            if not sa or sa == sb:
                return sb
            diff = self.a*self.a - d*self.b*self.b
            return sa * ((diff > 0) - (diff < 0))

        def encode(self):
            if not self.b:
                return str(self.a)
            return [str(self.a), str(self.b)]

    trial = F(isqrt(d.numerator), isqrt(d.denominator))
    root = K(trial) if trial*trial == d else K(0, 1)
    return K, root


def box_value(coeff, x, v):
    c, lx, lv, xx, xv, vv = coeff
    return c + x*(lx + xx*x + xv*v) + v*(lv + vv*v)


def box_minimum(coeff, zero, cap):
    _, lx, lv, xx, xv, vv = coeff
    points = [(x, v) for x in (zero, cap) for v in (zero, cap)]
    if vv.sign():
        for x in (zero, cap):
            points.append((x, -(lv + xv*x)/(2*vv)))
    if xx.sign():
        for v in (zero, cap):
            points.append((-(lx + xv*v)/(2*xx), v))
    det = 4*xx*vv - xv*xv
    if det.sign():
        points.append(((xv*lv - 2*vv*lx)/det, (xv*lx - 2*xx*lv)/det))
    best = None
    for x, v in points:
        if min(x.sign(), v.sign(), (cap-x).sign(), (cap-v).sign()) < 0:
            continue
        value = box_value(coeff, x, v)
        if best is None or (value-best[0]).sign() < 0:
            best = (value, x, v)
    return best


def bellman_pair(m, s, h, g, u, cap_loss):
    t = 1-h

    def curvature(e, capped):
        if capped:
            return g*h*h, F(0), F(0), F(1)
        return g*h*(h+e), e*e/4, -g*t*t, 1+e

    a, b, c, d = curvature(m, cap_loss)
    A, B, C, D = curvature(s, False)
    # Matrix product for f_loss composed with f_gain.
    aa, bb = a*A+b*C, a*B+b*D
    cc, dd = c*A+d*C, c*B+d*D
    diff = dd-aa
    discriminant = diff*diff + 4*bb*cc
    require(diff > 0 and discriminant >= 0)
    K, root = quadratic_field(discriminant)
    z0 = 2*bb/(diff+root)
    z1 = (A*z0+B)/(C*z0+D)

    def terms(e, z, capped):
        den = 1+e-g*t*t*z
        cross = e+2*g*h*t*z
        require(den.sign() > 0)
        if capped:
            return den, cross, cross*u, g*h
        base = cross/(2*den)
        return den, cross, base, g*h + g*t*base

    loss = terms(m, z1, cap_loss)
    gain = terms(s, z0, False)
    y0 = (loss[2] + loss[3]*gain[2])/(1-loss[3]*gain[3])
    y1 = gain[2] + gain[3]*y0

    def action_and_constant(term, y, capped):
        den, cross = term[:2]
        lin = 1+g*t*y
        if capped:
            return (K(u), K(0)), (lin-den*u)*u
        return (lin/(2*den), cross/(2*den)), lin*lin/(4*den)

    rule0, k0 = action_and_constant(loss, y1, cap_loss)
    rule1, k1 = action_and_constant(gain, y0, False)
    c0 = (k0+g*k1)/(1-g*g)
    c1 = k1+g*c0
    pieces = [(c0, y0, z0), (c1, y1, z1)]
    rules = [rule0, rule1]
    names = ['loss', 'gain']
    tests = []
    zero, cap = K(0), K(u)
    for i, e in enumerate((m, s)):
        ci, yi, zi = pieces[i]
        intercept, slope = rules[i]
        for x in (zero, cap):
            v = intercept+slope*x
            require(v.sign() >= 0 and (cap-v).sign() >= 0)
        for j, (cj, yj, zj) in enumerate(pieces):
            coeff = (ci-g*cj, yi-g*h*yj, -1-g*t*yj,
                     zi-g*h*h*zj, -e-2*g*h*t*zj, 1+e-g*t*t*zj)
            minimum, x_min, v_min = box_minimum(coeff, zero, cap)
            require(minimum.sign() >= 0)
            if i != j:
                for x in (zero, cap/2, cap):
                    require(box_value(coeff, x, intercept+slope*x).sign() == 0)
            tests.append({'current': names[i], 'continuation': names[j],
                          'minimum_slack': minimum.encode(),
                          'minimizing_state_price': [x_min.encode(), v_min.encode()],
                          'attained_along_current_rule': i != j})
    proof = {
        'kind': 'global_continuous_Bellman_certificate',
        'radicand': str(discriminant),
        'exact_scalar_encoding': 'A string is rational. A pair [A,B] represents A+B*sqrt(radicand).',
        'coordinates': 'x=r/price_unit, v=p/price_unit, W=V/profit_unit',
        'value_rule': 'W=max(W_loss,W_gain). Each coefficient list is in ascending power order.',
        'pieces': {names[i]: [k.encode() for k in pieces[i]] for i in range(2)},
        'slack_definition': 'W_current(x)-v*(1+e*x-(1+e)*v)-gamma*W_continuation(alpha*x+(1-alpha)*v), e=eta_current/a',
        'slack_domain': '0<=x,v<=U/price_unit', 'branch_tests': tests
    }
    policy = {
        'kind': 'stationary_feedback', 'select': 'loss if W_loss(x)>=W_gain(x), gain otherwise',
        'formula': 'p=price_unit*(intercept+slope*x), x=r/price_unit',
        'rules': {names[i]: {'intercept': rules[i][0].encode(), 'slope': rules[i][1].encode()} for i in range(2)}
    }

    def evaluate(x, price_unit, profit_unit):
        values = [c + x*(y+z*x) for c, y, z in pieces]
        index = 0 if (values[0]-values[1]).sign() >= 0 else 1
        base, slope = rules[index]
        price = ((base+slope*x)*price_unit).encode()
        val = (values[index]*profit_unit).encode()
        return {'first_price': price, 'value': val, 'lower_bound': val, 'upper_bound': val}

    return proof, policy, evaluate


def static_candidates(x, m, s, u):
    result = []
    for e in (m, s):
        price = min(u, (1+e*x)/(2*(1+e)))
        value = price*(1+e*x-(1+e)*price)
        result.append((value, price))
    return result


def finite_number(value):
    if type(value) is not F:
        raise ValueError('Expected a finite JSON number')
    return value


def validate(data):
    fields = ('b', 'a', 'eta_plus', 'eta_minus', 'U')
    b, a, plus, minus, U = [finite_number(data[k]) for k in fields]
    h, g, initial = [finite_number(data[k]) for k in ('alpha', 'gamma', 'r_0')]
    if not (a > 0 and b > 0 and plus > minus >= 0 and b/(2*a) <= U <= b/(a+minus)):
        raise ValueError('Inadmissible demand parameters or price cap')
    if not (0 <= h < 1 and 0 <= g < 1 and 0 <= initial <= U):
        raise ValueError('Inadmissible memory, discount or initial state')
    if 'r' in data and not 0 <= finite_number(data['r']) <= U:
        raise ValueError('Bellman query state outside [0,U]')
    derived = data['derived']
    if not isinstance(derived, dict) or set(derived) != {'demand', 'profit'}:
        raise ValueError('Expected derived demand and profit records')
    profit = derived['profit']
    if not isinstance(profit, dict) or set(profit) != {'family', 'demand'} or profit['family'] != 'zero_marginal_cost_revenue':
        raise ValueError('Invalid derived profit record')
    for rec in (derived['demand'], profit['demand']):
        if not isinstance(rec, dict) or set(rec) != set(fields) | {'family'} or rec['family'] != 'gain_seeking_reference_price':
            raise ValueError('Invalid derived demand record')
        if any(finite_number(rec[k]) != data[k] for k in fields):
            raise ValueError('Inconsistent derived demand coefficients')


def solve(data, identity):
    validate(data)
    a, b = data['a'], data['b']
    price_unit = b/a
    profit_unit = b*price_unit
    u = data['U']/price_unit
    m, s = data['eta_minus']/a, data['eta_plus']/a
    h, g = data['alpha'], data['gamma']
    result = {'instance_id': identity}

    def at_zero_discount(x, pu, vu):
        candidates = static_candidates(x, m, s, u)
        value, price = max(candidates)
        val = str(vu*value)
        return {'first_price': str(pu*price), 'value': val, 'lower_bound': val, 'upper_bound': val,
                'branch_maxima_in_profit_units': [str(v) for v, _ in candidates]}

    def bounds(x, pu, vu):
        price = F(1, 2)
        e = s if x > price else m
        lo = price*(1-price)/(1-g) + price*e*(x-price)/(1-g*h)
        first = max(static_candidates(x, m, s, u))[0]
        per_period = max(static_candidates(u, m, s, u))[0]
        return {'first_price': str(pu*price), 'lower_bound': str(vu*lo),
                'upper_bound': str(vu*(first+g*per_period/(1-g)))}

    if g == 0:
        status = 'optimal'
        proof = {'kind': 'continuous_branch_maxima', 'time_zero_weight': 1,
                 'branch_order': ['loss', 'gain'], 'later_weights': 0,
                 'coordinates': 'x=r/price_unit, u=U/price_unit, e=eta_branch/a'}
        policy = {'kind': 'stationary_feedback',
                  'formula': 'For each branch use v=min(u,(1+e*x)/(2*(1+e))). Choose the lexicographically greatest (v*(1+e*x-(1+e)*v),v) and charge price_unit*v.'}
        evaluate = at_zero_discount
    else:
        for cap_loss in (False, True):
            try:
                proof, policy, evaluate = bellman_pair(m, s, h, g, u, cap_loss)
            except (OutsideCertificate, ZeroDivisionError):
                continue
            status = 'optimal'
            break
        else:
            status = 'certified_bounds'
            proof = {'kind': 'feasible_constant_policy_and_global_upper_bound',
                     'lower': 'Exact infinite return of p=b/(2a), using r_t=p+alpha^t*(r_0-p).',
                     'upper': 'Static maximum at the given state plus gamma/(1-gamma) times the static maximum at U. Profit is nondecreasing in the state at every price.'}
            policy = {'kind': 'constant_feasible_sequence', 'price_all_periods': str(price_unit/2)}
            evaluate = bounds
    proof.update(price_unit=str(price_unit), profit_unit=str(profit_unit))
    initial = evaluate(data['r_0']/price_unit, price_unit, profit_unit)
    policy['first_price'] = initial.pop('first_price')
    result.update(status=status, actions=policy, certificate=proof, **initial)
    if 'r' in data:
        query = evaluate(data['r']/price_unit, price_unit, profit_unit)
        query['r'] = str(data['r'])
        result['bellman_query'] = query
    return result


def reject_constant(token):
    raise ValueError('Nonfinite number: ' + token)


def explicit_path(data,solution,time_limit):
    import gurobipy as gp
    from scipy.sparse import diags
    import numpy as np
    from publication_check import path_coefficients,path_wire
    n=int(data['explicit_periods']);h=float(data['alpha']);x0=float(data['r_0']*data['a']/data['b'])
    diff,rule=path_coefficients(solution)
    intercept=np.empty(n);slope=np.empty(n);state=x0
    # The exact Bellman certificate chooses a globally optimal branch at every
    # reachable state. Each selected face gives a linear optimal action equation.
    for i in range(n):
        gap=diff[0]+state*(diff[1]+state*diff[2])
        intercept[i],slope[i]=rule[0 if gap>=0 else 1]
        price=intercept[i]+slope[i]*state
        state=h*state+(1-h)*price
    size=2*n
    d1=np.empty(size-1);d1[::2]=-(1-h);d1[1::2]=-slope[1:]
    d2=np.zeros(size-2);d2[1::2]=-h
    matrix=diags((np.ones(size),d1,d2),(0,-1,-2),shape=(size,size),format='csr')
    matrix.eliminate_zeros()
    right=np.zeros(size);right[::2]=intercept;right[0]+=slope[0]*x0;right[1]=h*x0
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.start()
        with gp.Model(env=env) as model:
            model.Params.TimeLimit=time_limit
            model.Params.Threads=1;model.Params.Method=1;model.Params.SoftMemLimit=2.8
            values=model.addMVar(size,lb=0,ub=float(data['U']*data['a']/data['b']))
            model.addMConstr(matrix,values,'=',right)
            del matrix,d1,d2,right,intercept,slope
            model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise ValueError('Certified path linear system did not solve, status '+str(model.Status))
            coords=values.X
            return {'representation':'normalized_f64le_zlib_base64','periods':n,'posted_prices':path_wire(coords[::2]),'next_reference_prices':path_wire(coords[1::2]),'native_model':{'variables':model.NumVars,'linear_constraints':model.NumConstrs,'nonzeros':model.NumNZs,'status':'OPTIMAL','seconds':model.Runtime}}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit',type=int,default=3600)
    args = parser.parse_args()
    if not 0<args.time_limit<=3600:parser.error('limit must be in (0,3600]')
    identity = None
    try:
        with open(args.instance, encoding='utf-8-sig') as stream:
            data = json.load(stream, parse_int=F, parse_float=F, parse_constant=reject_constant)
        if not isinstance(data, dict):
            raise ValueError('Expected an instance object')
        name = data.get('instance_id')
        if name is None and isinstance(data.get('metadata'), dict):
            name = data['metadata'].get('instance_id')
        if not isinstance(name, str) or not name:
            raise ValueError('Expected a nonempty instance_id')
        identity = name
        result = solve(data, identity)
        if 'explicit_periods' in data:
            result['time_trajectory']=explicit_path(data,result,args.time_limit)
    except (OSError, ValueError, KeyError, TypeError) as error:
        result = {'instance_id': identity, 'status': 'invalid_instance', 'actions': None,
                  'certificate': {'reason': str(error)}}
    with open(args.output, 'w', encoding='utf-8') as stream:
        json.dump(result, stream, indent=2, allow_nan=False)
        stream.write('\n')


if __name__ == '__main__':
    main()
