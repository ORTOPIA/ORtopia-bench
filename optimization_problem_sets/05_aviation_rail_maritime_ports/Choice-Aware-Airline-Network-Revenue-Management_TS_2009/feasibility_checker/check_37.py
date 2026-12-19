"""Re-evaluate every D1 row at the returned affine coefficients."""
import math
from fractions import Fraction
from check_common import Audit, exact_keys, failure, number, numbers, source, start

SOURCE_SHA256 = 'bc154437397a869af62415c17abd037d8917dbb387f71ab7f183526d6d2069f8'


def check_choice_horizon(data,result,audit):
    import numpy as np
    import base64,zlib
    t=data['tau'];x=result['variables'];f=data['f']
    if x.get('encoding')=='theta_and_v_little_endian_binary64':
        binary=base64.b64decode(x['coefficients'],validate=True)
        z=zlib.decompressobj();raw=z.decompress(binary,16*t+1)
        if len(raw)!=16*t or not z.eof or z.unused_data:raise ValueError('Incomplete D1 coefficients')
        v=np.frombuffer(raw,dtype='<f8').reshape(t,2)
    else:
        if len(x)!=2*t:raise ValueError('Missing affine coefficients')
        v=np.array([[x['theta[%d]'%(i+1)],x['V[%d,1]'%(i+1)]] for i in range(t)],dtype=float)
    if not np.isfinite(v).all():raise ValueError('Non-finite D1 coefficient')
    shift=v[:,0]-np.r_[v[1:,0],0.]
    if np.min(shift)<-1e-7:raise ValueError('Infeasible empty-capacity inequality')
    future=np.r_[v[1:,1],0.]
    gains=[]
    for j in range(4):
        p,q=(float(data['lambda'])*float(data['P'][str(j)].get(str(i),0)) for i in (1,2))
        reward=p*f[0]+q*f[1];survival=1-p-q
        if np.any(shift+v[:,1]-survival*future<reward-1e-7):raise ValueError('Infeasible offer-set inequality')
        gains.append((reward,survival))
    audit.objective=float(v[0].sum())
    # A feasible flow on the two inventory states supplies a global lower
    # bound. Greedy action uses the submitted next-period affine prices.
    acts=np.argmax(np.array([r+(surv-1)*future for r,surv in gains]),axis=0)
    probs=np.array([u[1] for u in gains])[acts]
    pay=np.array([u[0] for u in gains])[acts]
    mass=np.r_[1.,np.cumprod(probs[:-1])]
    lower=float(np.dot(mass,pay))
    return audit.finish(result,dict(source_D1_rows=5*t,primal_feasible_revenue=lower,
        optimality_gap=audit.objective-lower))


def check(data, result, source_path=None):
    audit = None
    try:
        audit = start(data,result)
        if data.get('metadata',{}).get('layout')=='one_resource_choice_D1':return check_choice_horizon(data,result,audit)
        s = source(source_path, SOURCE_SHA256, __file__)
        c = s.validate(numbers(data, decimal=True))
        m, n, T = c['m'], c['n'], c['tau']
        v = result['variables']
        names = [f'theta[{t}]' for t in range(1, T+1)]
        names += [f'V[{t},{i}]' for t in range(1, T+1) for i in range(1, m+1)]
        exact_keys(v, names, 'D1 variables')
        theta = [number(v[f'theta[{t}]']) for t in range(1, T+1)] + [0.]
        V = [[number(v[f'V[{t},{i}]']) for i in range(1, m+1)] for t in range(1, T+1)] + [[0.]*m]
        audit.objective = theta[0] + math.fsum(float(c['c'][i])*V[0][i] for i in range(m))
        pairs = 0
        for x in s.states(c['c']):
            mask = sum(1 << j for j in range(n) if all(x[i] >= c['A'][i][j] for i in range(m)))
            subset = mask
            while True:
                probs = c['P'][str(subset)]
                demand = [Fraction(0)]*m
                revenue = Fraction(0)
                for j in s.members(subset):
                    weight = c['lambda'] * Fraction(probs[str(j+1)])
                    revenue += weight*c['f'][j]
                    for i in range(m):
                        demand[i] += weight*c['A'][i][j]
                for t in range(T):
                    lhs = math.fsum([theta[t], -theta[t+1]] +
                        [float(x[i])*V[t][i] - float(Fraction(x[i])-demand[i])*V[t+1][i] for i in range(m)])
                    audit.ge('D1_all_time_state_offer_rows', lhs, float(revenue))
                pairs += 1
                if subset == 0:
                    break
                subset = (subset-1) & mask
        return audit.finish(result, {'source_sha256': SOURCE_SHA256, 'state_offer_pairs': pairs,
                                     'free_affine_variables': len(names), 'terminal_values_substituted': 0})
    except Exception as exc:
        return failure(exc, audit)
