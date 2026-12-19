"""Pure mathematical solution checks. No optimizer, reference answer, or trusted result flags.
Selected validation/residual functions retained from the reviewed solver.
Source SHA256: b4788d3314c46c88f339a3895921e179c5978fe117755f6515d8463368700409
"""
import math
import itertools
import json
import sys
from decimal import Decimal, localcontext
from fractions import Fraction
from types import SimpleNamespace
def require(obj, key, path):
    if not isinstance(obj, dict):
        raise ValueError(path + ': expected an object')
    if key not in obj:
        raise ValueError(path + '.' + key + ': required field is missing')
    return obj[key]

def integer(value, path, minimum=None):
    if type(value) is not int:
        raise ValueError(path + ': expected an integer')
    if minimum is not None and value < minimum:
        raise ValueError(path + ': must be >= ' + str(minimum))
    return value

def number(value, path):
    if isinstance(value, bool) or not isinstance(value, (int, Decimal)):
        raise ValueError(path + ': expected a finite JSON number')
    if isinstance(value, Decimal) and not value.is_finite():
        raise ValueError(path + ': expected a finite JSON number')
    return Fraction(value)

def array(value, length, path):
    if not isinstance(value, list) or len(value) != length:
        raise ValueError(path + ': expected an array of length ' + str(length))
    return value

def numeric_array(value, length, path):
    return [number(v, path + '[' + str(i) + ']')
            for i, v in enumerate(array(value, length, path))]

def mask_table(value, count, path):
    if not isinstance(value, dict) or len(value) != count:
        raise ValueError(path + ': expected exactly ' + str(count) + ' subset-mask keys')
    for mask in range(count):
        if str(mask) not in value:
            raise ValueError(path + ': missing canonical mask key ' + str(mask))
    return value

def exact_nondominated(q, r):
    """Evaluate the two Definition 1 LP optima in exact rational arithmetic.

    A simplex intersected by one halfspace has only original vertices and
    edge/boundary intersections as vertices. These enumerations therefore
    optimize over ALL mixtures, not a restricted witness family. Coincident
    coefficient points can be deduplicated for witness enumeration only.
    """
    points = list(dict.fromkeys(zip(q, r)))
    classification = {}
    for qt, rt in points:
        best_r = max(ra for qa, ra in points if qa <= qt)
        best_q = min(qa for qa, ra in points if ra >= rt)
        for i, (qa, ra) in enumerate(points):
            for j in range(i):
                qb, rb = points[j]
                if qa != qb:
                    theta = (qt - qb) / (qa - qb)
                    if 0 <= theta <= 1:
                        best_r = max(best_r, theta * ra + (1 - theta) * rb)
                if ra != rb:
                    theta = (rt - rb) / (ra - rb)
                    if 0 <= theta <= 1:
                        best_q = min(best_q, theta * qa + (1 - theta) * qb)
        classification[(qt, rt)] = best_r <= rt and best_q >= qt
    return {i for i in range(len(q)) if classification[(q[i], r[i])]}

def validate(data):
    if not isinstance(data, dict):
        raise ValueError('Instance root must be an object')
    meta = require(data, 'metadata', 'input')
    iid = require(meta, 'instance_id', 'metadata')
    if not isinstance(iid, str):
        raise ValueError('metadata.instance_id: expected a string')
    size = require(meta, 'size', 'metadata')
    if size not in ('small', 'medium', 'large'):
        raise ValueError('metadata.size: expected small, medium, or large')
    integer(require(meta, 'scale', 'metadata'), 'metadata.scale', 1)
    integer(require(meta, 'seed', 'metadata'), 'metadata.seed')
    if not isinstance(require(meta, 'generator', 'metadata'), str):
        raise ValueError('metadata.generator: expected a string')
    n = integer(require(data, 'n', 'input'), 'n', 1)
    C = integer(require(data, 'C', 'input'), 'C', 0)
    T = integer(require(data, 'T', 'input'), 'T', 0)
    fares = numeric_array(require(data, 'r', 'input'), n, 'r')
    if any(v < 0 for v in fares) or any(fares[i] < fares[i + 1] for i in range(n - 1)):
        raise ValueError('r: fares must be nonnegative and nonincreasing')
    arrival = number(require(data, 'lambda', 'input'), 'lambda')
    if not 0 <= arrival <= 1:
        raise ValueError('lambda: must be in [0,1]')
    B = 1
    for _ in range(n):
        B *= 2
    P = mask_table(require(data, 'P', 'input'), B, 'P')
    derived = require(data, 'derived', 'input')
    q_input = mask_table(require(derived, 'Q', 'derived'), B, 'derived.Q')
    r_input = mask_table(require(derived, 'R', 'derived'), B, 'derived.R')
    sets = require(derived, 'S', 'derived')
    m = integer(require(derived, 'm', 'derived'), 'derived.m', 1)
    if m > B:
        raise ValueError('derived.m: cannot exceed 2^n')
    array(sets, m, 'derived.S')
    qk = numeric_array(require(derived, 'Q_k', 'derived'), m, 'derived.Q_k')
    rk = numeric_array(require(derived, 'R_k', 'derived'), m, 'derived.R_k')
    boundaries = require(data, 'derived_boundaries', 'input')
    corner = number(require(boundaries, 'V0_0', 'derived_boundaries'), 'derived_boundaries.V0_0')
    if corner != 0:
        raise ValueError('derived_boundaries.V0_0: must equal zero by the supplied empty-period derivation')
    q, revenues = [], []
    for mask in range(B):
        key = str(mask)
        row = numeric_array(P[key], n + 1, 'P.' + key)
        if any(v < 0 or v > 1 for v in row):
            raise ValueError('P.' + key + ': probabilities must be in [0,1]')
        for j in range(1, n + 1):
            if not mask & (1 << (j - 1)) and row[j] != 0:
                raise ValueError('P.' + key + ': unavailable product ' + str(j) + ' has nonzero probability')
        if sum(row) != 1:
            raise ValueError('P.' + key + ': probabilities do not sum exactly to one as decimal rationals')
        qi = sum(row[1:], Fraction(0))
        ri = sum((row[j] * fares[j - 1] for j in range(1, n + 1)), Fraction(0))
        if number(q_input[key], 'derived.Q.' + key) != qi or qi != 1 - row[0]:
            raise ValueError('derived.Q.' + key + ': inconsistent with P')
        if number(r_input[key], 'derived.R.' + key) != ri:
            raise ValueError('derived.R.' + key + ': inconsistent with P and r')
        q.append(qi)
        revenues.append(ri)
    masks = []
    for k, products in enumerate(sets):
        path = 'derived.S[' + str(k) + ']'
        if not isinstance(products, list):
            raise ValueError(path + ': expected an array')
        previous, mask = 0, 0
        for product in products:
            integer(product, path, 1)
            if product > n or product <= previous:
                raise ValueError(path + ': indices must be strictly increasing and lie in 1,...,n')
            mask |= 1 << (product - 1)
            previous = product
        masks.append(mask)
        if qk[k] != q[mask] or rk[k] != revenues[mask]:
            raise ValueError(path + ': indexed coefficients do not match subset aggregates')
    if len(set(masks)) != m:
        raise ValueError('derived.S: duplicate subsets')
    if any(qk[k] > qk[k + 1] or rk[k] > rk[k + 1] for k in range(m - 1)):
        raise ValueError('derived.S: Q and R must both be nondecreasing')
    expected = exact_nondominated(q, revenues)
    if set(masks) != expected:
        raise ValueError('derived.S: not the complete Definition 1 family; missing masks=' +
                         str(sorted(expected - set(masks))) + '; extra masks=' +
                         str(sorted(set(masks) - expected)))
    return n, C, T, fares, arrival, m, qk, rk, masks

def _need(condition, message):
    if not condition: raise ValueError(message)

def _number(value):
    _need(type(value) in (int,float,Decimal) and math.isfinite(value), 'expected finite number')
    return float(value)

def _equal(left,right,label,atol=1e-6,rtol=1e-9):
    a,b=_number(left),_number(right)
    _need(abs(a-b)<=atol+rtol*max(1.,abs(a),abs(b)),label+' mismatch')

def _decimalize(value):
    if isinstance(value,dict):return {k:_decimalize(v) for k,v in value.items()}
    if isinstance(value,list):return [_decimalize(v) for v in value]
    if isinstance(value,float):
        _need(math.isfinite(value),'nonfinite input');return Decimal(str(value))
    return value

def check(data,result,source_path=None):
    try:
        _need(isinstance(data,dict) and isinstance(result,dict),'expected JSON objects')
        _need(result.get('instance_id')==data.get('metadata',{}).get('instance_id'),'instance_id mismatch')
        answer=_check(data,result)
        return {'passed':True,'objective':answer.pop('objective'),'evidence':answer}
    except (ValueError,TypeError,KeyError,IndexError,RuntimeError,OverflowError,ArithmeticError) as exc:
        return {'passed':False,'objective':None,'evidence':{'error':str(exc)}}

def check_large(data,result):
    n,C,T,fares,arrival,m,qk,rk,masks=validate(_decimalize(data))
    import numpy as np
    a=result['variables']
    def array_field(key,shape):
        x=np.asarray(a[key],dtype=float)
        _need(x.shape==shape and np.isfinite(x).all(),key+' has bad dimensions or nonfinite entries')
        return x
    V=array_field('V',(T+1,C+1));delta=array_field('Delta',(T,C));policy=array_field('k',(T,C))
    values=array_field('action_value',(m,T,C));select=np.rint(policy).astype(int)
    _need(a['selector_encoding']=='one_at_selected_k' and np.all(select==policy) and np.all((1<=select)&(select<=m)),'invalid selector')
    def equal(x,y,label):
        _need(bool(np.allclose(x,y,rtol=1e-9,atol=1e-6)),label)
    equal(V[0,:],0,'deadline');equal(V[1:,0],0,'zero inventory')
    equal(delta,V[:-1,1:]-V[:-1,:-1],'marginal values')
    for j in range(m):
        gain=float(arrival*rk[j]);sale=float(arrival*qk[j])
        equal(values[j],V[:-1,1:]+gain-sale*delta,'candidate value')
    equal(np.max(values,axis=0),V[1:,1:],'Bellman equalities')
    equal(np.take_along_axis(values,(select-1)[None,:,:],axis=0)[0],V[1:,1:],'maximal selected action')
    equal(V[-1,-1],_number(result['objective_value']),'reported objective')
    return {'objective':float(V[-1,-1]),'complete_nondominated_family_size':m,'state_action_checks':C*T*m,
            'scope':'all original values, marginal identities, actions, one-hot selectors, boundaries and maxima'}


def check_compact_offers(data,result):
    import base64,zlib,math
    import numpy as np
    n,C,T,fares,arrival,m,qk,rk,masks=validate(_decimalize(data))
    sol=result['variables'];expected=T*C
    raw=zlib.decompressobj();buf=raw.decompress(base64.b64decode(sol['offers'],validate=True),expected+1)
    _need(raw.eof and not raw.unused_data and not raw.unconsumed_tail and len(buf)==expected,'complete offer decisions')
    ids=np.frombuffer(buf,'u1').reshape(T,C);_need(ids.min()>=1 and ids.max()<=m,'offer index outside set')
    purchase=np.array([float(arrival*z) for z in qk]);gain=np.array([float(arrival*z) for z in rk]);V=np.zeros(C+1);optimal=V.copy()
    for t in range(T):
        action=ids[t]-1
        d=V[1:]-V[:-1];new=V.copy();new[1:]+=gain[action]-purchase[action]*d;V=new
        d=optimal[1:]-optimal[:-1];optimal[1:]+=np.max(gain[:,None]-purchase[:,None]*d[None,:],axis=0)
    if 'objective_value' in result:_need(math.isfinite(float(result['objective_value'])) and abs(V[C]-float(result['objective_value']))<1.e-6,'submitted policy return')
    if result.get('status')=='OPTIMAL':_need(abs(optimal[C]-V[C])<1.e-6,'invalid optimum')
    return {'objective':float(V[C]),'all_offer_decisions':expected,'reachable_from_initial_capacity':C*T-C*(C-1)//2,'global_bound':float(optimal[C])}


def _check(data,result):
    if result.get('variables',{}).get('selector_encoding')=='packed_offer_per_time_and_capacity':return check_compact_offers(data,result)
    if result.get('variables',{}).get('selector_encoding')=='one_at_selected_k':return check_large(data,result)
    n,C,T,fares,arrival,m,qk,rk,masks=validate(_decimalize(data))
    v=result['variables']; V=v['V']; delta=v['Delta']; policies=v['k']
    array(V,T+1,'V');array(delta,T,'Delta');array(policies,T,'k')
    for row in V: array(row,C+1,'V row');[_number(x) for x in row]
    for row in delta:array(row,C,'Delta row');[_number(x) for x in row]
    for row in policies:array(row,C,'k row');[_number(x) for x in row]
    actual=v['all_model_variables'];_need(isinstance(actual,dict),'missing full variable map')
    names=set();max_scaled=0.;equations=0
    def eq(a,b,label):
        nonlocal max_scaled,equations
        a,b=_number(a),_number(b);_equal(a,b,label)
        max_scaled=max(max_scaled,abs(a-b)/max(1.,abs(a),abs(b)));equations+=1
    for t in range(T+1):
        for x in range(C+1):
            name='V[%d,%d]'%(t,x);names.add(name);eq(actual[name],V[t][x],name+' export')
            if t==0 or x==0:eq(V[t][x],0,name+' boundary')
    for t in range(1,T+1):
        for x in range(1,C+1):
            d=delta[t-1][x-1];kvalue=_number(policies[t-1][x-1]);k=round(kvalue)
            _need(abs(k-kvalue)<=1e-6 and 1<=k<=m,'invalid action index')
            eq(d,V[t-1][x]-V[t-1][x-1],'marginal value')
            for prefix,value in [('Delta',d),('k',kvalue)]:
                name='%s[%d,%d]'%(prefix,t,x);names.add(name);eq(actual[name],value,name+' export')
            actions=[float(arrival*rk[j])+float(1-arrival*qk[j])*V[t-1][x]+
                     float(arrival*qk[j])*V[t-1][x-1] for j in range(m)]
            eq(V[t][x],max(actions),'Bellman MAX');eq(V[t][x],actions[k-1],'selected maximizing action')
            y=[]
            for j in range(1,m+1):
                name='action_value[%d,%d,%d]'%(t,x,j);names.add(name);eq(actual[name],actions[j-1],name)
                name='y[%d,%d,%d]'%(t,x,j);names.add(name);value=_number(actual[name]);choice=round(value)
                _need(choice in (0,1) and abs(choice-value)<=1e-6,'selector not binary')
                y.append(choice)
                if choice:eq(V[t][x],actions[j-1],'indicator equality')
            _need(sum(y)==1 and sum((j+1)*value for j,value in enumerate(y))==k,'selector/action link')
    _need(set(actual)==names,'full variable map has missing or extra indices')
    eq(result['objective_value'],V[T][C],'reported objective')
    return {'objective':float(V[T][C]),'scope':'all boundaries, marginal values, Bellman maxima, action selectors',
            'equations_checked':equations,'max_scaled_residual':max_scaled,
            'complete_nondominated_family_size':m,'used_reference_solution':False,'used_result_pass_flags':False}
