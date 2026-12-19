"""Check the policy and extremal martingale against the source theorems.""" 
import hashlib
import json
from pathlib import Path
from independent_exact_checker import check as check_policy

def contingent_orders(data, result, submitted=None, compare_optimum=True):
    import base64, zlib, math
    import numpy as np
    from fractions import Fraction as F
    def q(x):return F(x['numerator'],x['denominator'])
    T=data['T'];U=q(data['U']);mu=q(data['mu']);x0=q(data['x_0'])
    policy=result['variables']['policy']['tables'];adverse=result['variables']['adversary']['tables']
    all_numbers=[U,mu,x0]
    for regular,robust in zip(policy,adverse):
        all_numbers.extend(map(q,regular['mean_cutpoints']+regular['base_stock']+robust['A']))
    denominator=math.lcm(*(v.denominator for v in all_numbers))
    def integer(v):return int(v*denominator)
    cap=integer(U)
    if 2*cap>=2**63:raise ValueError('history order integer precision exceeds int64')
    if submitted is not None:
        if submitted.get('encoding')!='breadth_first_conditional_orders_i64' or submitted['denominator']!=denominator or len(submitted['orders'])!=T:raise ValueError('invalid conditional order encoding')
    mean=np.array([integer(mu)],dtype=np.int64)
    previous=np.array([integer(x0)],dtype=np.int64)
    total=selectable=0
    encoded=[]
    for layer,n in enumerate(range(T,0,-1)):
        stage=policy[n-1];grid=sorted({integer(q(x)) for x in adverse[n-1]['A'] if 0<=q(x)<=U})
        knots=np.array([integer(q(v)) for v in stage['mean_cutpoints']],dtype=np.int64)
        stocks=np.array([integer(q(v)) for v in stage['base_stock']],dtype=np.int64)
        location=np.maximum(0,np.searchsorted(knots,mean,side='left')-1)
        if np.max(location)>=len(stocks):raise ValueError('history mean outside policy support')
        threshold=np.where(mean==0,0,stocks[location])
        optimal=np.maximum(previous,threshold)
        if submitted is None:
            orders=optimal
            encoded.append(base64.b64encode(zlib.compress(orders.astype('<i8',copy=False).tobytes())).decode('ascii'))
        else:
            orders=np.frombuffer(zlib.decompress(base64.b64decode(submitted['orders'][layer],validate=True)),dtype='<i8')
            if len(orders)!=len(mean) or np.any(orders<0) or np.any(orders<previous) or np.any(orders>cap):
                raise ValueError('history policy violates original order capacity or irreversible stocking')
            if compare_optimum and not np.array_equal(orders,optimal):raise ValueError('history policy differs from its exact contingent certificate')
        total+=len(orders)
        if layer:selectable+=int(np.count_nonzero(mean>0))
        if n==1:break
        interior=(mean>0)&(mean<cap)
        branching=np.where(interior,len(grid),1)
        parents=np.repeat(np.arange(len(mean),dtype=np.int32),branching)
        first=np.cumsum(branching)-branching
        child=np.arange(len(parents))-first[parents]
        new_mean=np.where(interior[parents],np.asarray(grid,dtype=np.int64)[child],mean[parents])
        previous=orders[parents]-new_mean
        mean=new_mean
    if submitted is not None:return dict(history_orders=total,adjustable_orders_lower_bound=selectable)
    return dict(encoding='breadth_first_conditional_orders_i64',denominator=denominator,orders=encoded,
                history_orders=total,adjustable_orders_lower_bound=selectable)


def check(instance_path, solution_path):
    raw = Path(instance_path).read_bytes()
    data = json.loads(raw)
    result = json.loads(Path(solution_path).read_bytes())
    if "status" in result:
        if result["status"] != "EXACT_OPTIMAL" or result["execution_binding"]["raw_input_sha256"] != hashlib.sha256(raw).hexdigest():
            raise ValueError("Exact solution does not belong to this input")
    else:
        primitives = {k:data[k] for k in ("T","U","b","x_0","mu","holding_cost")}
        encoded = json.dumps(primitives,sort_keys=True,separators=(",",":")).encode()
        result = {**result, "schema":"paper31-exact-rational-source-backend-v1",
                  "input_model_sha256":hashlib.sha256(encoded).hexdigest()}
    theorem=check_policy(data, result)
    if theorem.get('passed') and data.get('metadata',{}).get('finite_model')=='theorem7_full_history_orders':
        detail=contingent_orders(data,result,result['history_policy'])
        theorem['evidence'].update(detail)
    return theorem
