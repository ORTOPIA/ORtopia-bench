"""Replay full-horizon PCP at actual returned x, including objective constants."""
import math
from fractions import Fraction
from check_common import failure, need, number, numbers, source, start

SOURCE_SHA256 = '276ca0bf5f1d2a04aaef315d3010883fd8f8ba3c49d4beac4d67739fd580d493'
LEGACY_SOURCE_SHA256 = '716c13ef2018577113962d8953bd746a1ede30b8f86b479d5ebcc63c42b412c3'


def recurrent_check(data,result,audit):
    import collections
    F=Fraction;T=data['T'];seq=data['theta']['observations'];law=data['stochastic']
    need(type(T) is int and len(seq)==T and law['parameter_denominator']==64,'Complete original data')
    atom=[tuple(F(y,64) for y in row) for row in law['atom_numerators']]
    need(len(atom)==8,'Full finite support')
    x=result['variables'];freq=collections.Counter(seq)
    need(all('A'<=j<='H' for j in freq),'Observation labels')
    if 'x' in x:
        need(len(x['x'])==T,'Complete original action vector')
        stream=((1,atom[ord(code)-65],pair) for code,pair in zip(seq,x['x']))
    else:
        need(x.get('encoding')=='action_pair_for_each_observed_atom' and len(x.get('x_by_atom',()))==len(atom),'Action for every observed parameter')
        stream=((freq[chr(65+j)],a,pair) for j,(a,pair) in enumerate(zip(atom,x['x_by_atom'])))
    d0=d1=value=F(0);slots=0
    for count,(r,b,c),pair in stream:
        need(len(pair)==2,'Two action coordinates')
        u,v=(F(str(y)) for y in pair)
        need(0<=u<=1 and 0<=v<=1,'Source box constraints')
        slots+=count
        d0+=count*b*(u+v)/2;d1+=count*c*(u+v+u*u+v*v)/4
        value+=count*(r*(u+v)/2-(u*u+v*v)/8-F(1,8))
    budgets=[F(str(val)) for val in data['capacities']]
    need(slots==T and d0 <=budgets[0]+F(1,1000000) and d1<=budgets[1]+F(1,1000000),'Original cumulative feasibility')
    audit.objective=float(value)
    extra={'periods':T,'full_source_action_rows':4*T,'cumulative_budgets':2,'physical_observations_checked':len(seq)}
    if 'budget_multipliers' in x:
        mu,nu=map(lambda z:F(str(z)),x['budget_multipliers'])
        need(mu>=0 and nu>=0,'Nonnegative global resource prices')
        upper=mu*budgets[0]+nu*budgets[1]
        for j,(r,b,c) in enumerate(atom):
            # Supremum over each independent coordinate of the Lagrangian.
            lin=r/2-mu*b/2-nu*c/4;quad=F(1,8)+nu*c/4
            best=min(F(1),max(F(0),lin/(2*quad)))
            upper+=freq[chr(65+j)]*(2*(lin*best-quad*best*best)-F(1,8))
        gap=upper-value
        need(gap >= -F(1,1000000) and gap<=F(1,100000000)*T,'Full independent Lagrange optimality bound')
        extra['full_primal_dual_absolute_gap']=float(gap)
        extra['full_objective_upper_bound']=float(upper)
    return audit.finish(result,extra)


def check(data, result, source_path=None):
    audit = None
    try:
        audit = start(data, result)
        if isinstance(data.get('theta'),dict):return recurrent_check(data,result,audit)
        s = source(source_path, (SOURCE_SHA256, LEGACY_SOURCE_SHA256), __file__)
        d = s.parse_instance(numbers(data, decimal=True))
        x = result['variables']['x']
        need(isinstance(x, list) and len(x) == d['T'], 'Every horizon period is required')
        points = []
        rewards, uses = [], [[] for _ in range(d['m'])]
        for t, row in enumerate(x):
            need(isinstance(row, list) and len(row) == d['k'], 'Wrong action dimension')
            point = tuple(Fraction.from_float(number(v)) for v in row)
            need(s.evaluate_pred(d['X'], point), 'Action outside X at period ' + str(t+1))
            points.append(point)
            audit.counts['complete_action_set_membership'] = t+1
            total = point + d['theta'][t]
            rewards.append(float(s.evaluate_poly(d['reward'], total)))
            for i, poly in enumerate(d['consumption']):
                uses[i].append(float(s.evaluate_poly(poly, total)))
        for i in range(d['m']):
            audit.row('full_horizon_resource_'+str(i+1), math.fsum(uses[i]), float(d['capacities'][i]))
        audit.objective = math.fsum(rewards)
        # When native auxiliary variables are retained, the actual action
        # coordinates must agree; auxiliaries do not replace the original model.
        all_vars = result['variables'].get('all_model_variables', {})
        for value in all_vars.values(): number(value)
        for t in range(d['T']):
            for j in range(d['k']):
                key = f'x_t{t+1}_j{j+1}'
                if all_vars:
                    need(key in all_vars, 'Missing native action coordinate ' + key)
                    audit.eq('native_action_agreement', all_vars[key], x[t][j])
        return audit.finish(result, {'source_sha256': s.__source_sha256__, 'periods': d['T'],
            'budgets': d['m'], 'domain_test': 'Exact polynomial predicates at returned finite coordinates',
            'objective_constant_included': True})
    except Exception as exc:
        return failure(exc, audit)
