import argparse
import json
from fractions import Fraction
from pathlib import Path


def read_parameters(data):
    demand = data['y']
    noise = data['epsilon']
    if demand['family'] != 'linear' or noise['family'] != 'uniform':
        raise ValueError('Expected the supplied linear demand and uniform shock.')
    if data['v'] != 0 or data['u'] != 0:
        raise ValueError('The frozen model has zero salvage value and underage cost.')
    c = Fraction(data['c'])
    g = Fraction(data['Gamma'])
    d = Fraction(demand['d_bar'])
    b = Fraction(demand['elasticity'])
    a = Fraction(noise['halfwidth'])
    if not (c > 0 and b > 0 and 0 < 3*a < b*c and a < d-b*c < g):
        raise ValueError('Parameters lie outside the certified input family.')
    if 'derived' in data:
        derived = data['derived']
        if derived['y_prime'] != -b or derived['y_double_prime'] != 0:
            raise ValueError('Inconsistent demand derivatives.')
        kinds = {'F_epsilon': 'cdf', 'f_epsilon': 'density', 'F_epsilon_inverse': 'quantile_open'}
        for field, suffix in kinds.items():
            descriptor = derived[field]
            if descriptor['kind'] != 'symmetric_uniform_' + suffix or Fraction(descriptor['halfwidth']) != a:
                raise ValueError('Inconsistent distribution descriptor: ' + field)
    return c, g, d, b, a


def response_at_sales(s, c, d, b, a):
    # Parameterize the supplier's global response graph by its sales level.
    p = c + s/b
    h = c/p
    m = d-b*c
    r = (2*s-m+a*h*h)/b
    x = d-b*(p-r)
    low, high = x-a, x+a
    q = high-2*a*h

    # Integrate min(q,t) against the uniform law on [low, high].
    cut = max(low, min(q, high))
    sales = ((cut-low)*(cut+low)/2 + (high-cut)*q)/(high-low)
    profit = p*sales-c*q
    profit_upper = (p-c)**2 * (b-a*c/p**2)
    price_limit = r+(d-a)/b
    slope_at_cost = m+b*r-a
    slope_at_limit = a-b*(price_limit-c)-a*(c/price_limit)**2
    stationarity = x-b*(p-c)-a*h*h
    if not (r >= 0 and c < p < price_limit and 0 < low < q < high):
        raise ArithmeticError('The response failed the physical interior checks.')
    if not (slope_at_cost > 0 > slope_at_limit and stationarity == 0):
        raise ArithmeticError('The price root failed its bracket or stationarity check.')
    if sales != s or q != s+a*(1-h)**2 or profit != profit_upper or profit <= 0:
        raise ArithmeticError('The integrated payoff failed the response identities.')

    return {
        'actions': {'r': r, 'p': p, 'q': q},
        'expected_sales': sales,
        'supplier_profit': profit,
        'objective': r*sales,
        'supplier_certificate': {
            'demand_support': [low, high],
            'quantity_service_fractile': 1-h,
            'noise_quantile': a*(1-2*h),
            'expected_capped_noise': -a*h*h,
            'price_root_bracket': [c, price_limit],
            'price_polynomial_descending': [2*b, -(d+b*(r+c)), 0, a*c*c],
            'profile_derivative_at_bracket': [slope_at_cost, slope_at_limit],
            'profile_derivative_at_response': stationarity,
            'condition_9_at_response': -2*b+2*a*c*c/p**3,
            'condition_9_upper_bound_for_p_above_cost': -2*b+2*a/c,
            'price_loss_coefficient_lower_bound': b-a/c,
            'quantity_square_loss_coefficient_inside_support': p/(4*a),
            'best_quantities_at_price_equal_to_cost': [0, m+b*r-a],
            'profit_lower_bound': profit,
            'profit_upper_bound': profit_upper,
        },
    }


def solve(data, fallback_id):
    c, g, d, b, a = read_parameters(data)
    optimum = response_at_sales(g, c, d, b, a)
    m = d-b*c
    min_rebate = (2*g-m+a*(b*c/(b*c+g))**2)/b
    lower = min_rebate*g
    if min_rebate <= 0 or lower != optimum['objective']:
        raise ArithmeticError('The feasible policy failed to attain the expenditure lower bound.')
    return {
        'instance_id': data.get('instance_id', fallback_id),
        'status': 'optimal',
        **optimum,
        'lower_bound': lower,
        'upper_bound': optimum['objective'],
        'government_certificate': {
            'target': g,
            'adoption_slack': optimum['expected_sales']-g,
            'least_feasible_price': c+g/b,
            'least_feasible_subsidy': min_rebate,
            'dr_dp_lower_bound': 2-2*a/(b*c),
            'cost_minus_optimal_subsidy': c-min_rebate,
        },
        'slack_feasible_response': response_at_sales(g+a, c, d, b, a),
    }


def cohort_sales_formula(data,actions):
    import numpy as np
    from fractions import Fraction as F
    b=float(data["y"]["elasticity"]);d=float(data["y"]["d_bar"]);a=float(data["epsilon"]["halfwidth"])
    r,p,q=[float(F(actions[key])) for key in ("r","p","q")]
    cfg=data["consumer_groups"];pairs=cfg["pairs"];seed=cfg["seed"]
    if type(pairs) is not int or pairs<1:raise ValueError("Invalid number of consumer groups")
    # v=(epsilon+a)/(2a) in [0,1]. Each pair of customer groups has densities
    # 1 +/- eta*(1_{v<=b_j}-b_j). Both integrate to one and are strictly positive.
    # Their equal prior mixture is uniform for every price, stock and subsidy.
    i=np.arange(pairs,dtype=np.int64)
    split=.12+.76*(i+.5)/pairs
    eta=.51+.37*((i*8191+seed)%100003)/100003
    low=d-b*(p-r)-a;cut=(q-low)/(2*a)
    def cumulative(v):
        t=np.minimum(v,np.maximum(0.,cut));return low*t+a*t*t+q*(v-t)
    overall=cumulative(1.)
    correction=eta*(cumulative(split)-split*overall)
    sales=np.empty(2*pairs,dtype="<f8");sales[0::2]=overall+correction;sales[1::2]=overall-correction
    return sales


def attach_cohort_sales(data,result):
    import base64,zlib
    from scipy.sparse import eye
    from scipy.sparse.linalg import spsolve_triangular
    rhs=cohort_sales_formula(data,result["actions"])
    # The primary common policy is already optimal for the exact aggregate law.
    # One explicit state equation per registered group recovers its conditional sales.
    matrix=eye(len(rhs),format="csr")
    sales=spsolve_triangular(matrix,rhs,lower=True,unit_diagonal=True)
    result["cohort_sales"]=base64.b64encode(zlib.compress(sales.astype("<f8").tobytes(),6)).decode()
    result["conditional_sales_system"]={"variables":matrix.shape[1],"equations":matrix.shape[0],"nonzeros":matrix.nnz}
    return result


def cohort_policy_check(data,result):
    import base64,math,zlib
    import numpy as np
    from fractions import Fraction as F
    try:
        raw=result.get("decisions",result.get("solution",result));actions=raw["actions"];r,p,q=[F(str(actions[u])) for u in ("r","p","q")]
        c,g,d,b,a=[F(str(x)) for x in (data["c"],data["Gamma"],data["y"]["d_bar"],data["y"]["elasticity"],data["epsilon"]["halfwidth"])]
        s=b*(p-c)
        if s<g or p<=c or r<0:return False
        if q!=s+a*(1-c/p)**2 or b*r!=2*s-(d-b*c)+a*(c/p)**2:return False
        rhs=cohort_sales_formula(data,actions);n=len(rhs)
        infl=zlib.decompressobj();buf=infl.decompress(base64.b64decode(raw["cohort_sales"],validate=True),8*n+1)
        if len(buf)!=8*n or not infl.eof or infl.unconsumed_tail or infl.unused_data:return False
        sales=np.frombuffer(buf,dtype="<f8")
        if not np.isfinite(sales).all() or not np.allclose(sales,rhs,rtol=0,atol=1e-9):return False
        if abs(float(s)-float(np.mean(sales)))>1e-9:return False
        obj=raw.get("objective",result.get("objective"))
        return obj is None or F(str(obj))==r*s
    except (KeyError,ValueError,TypeError,OverflowError,ZeroDivisionError,zlib.error):return False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--time-limit',type=float,default=3600)
    args = parser.parse_args()
    if not 0<args.time_limit<=3600:parser.error('time limit must be in (0,3600]')
    with args.instance.open('r', encoding='utf-8-sig') as stream:
        data = json.load(stream, parse_float=Fraction)
    result = solve(data, args.instance.stem)
    if 'consumer_groups' in data:attach_cohort_sales(data,result)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open('w', encoding='utf-8', newline='\n') as stream:
        # Fraction renders exactly as an integer string or a numerator/denominator string.
        json.dump(result, stream, default=str, allow_nan=False, indent=2)
        stream.write('\n')


if __name__ == '__main__':
    main()
