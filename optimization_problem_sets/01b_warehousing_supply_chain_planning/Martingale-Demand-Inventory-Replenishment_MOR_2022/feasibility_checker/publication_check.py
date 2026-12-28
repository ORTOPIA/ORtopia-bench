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


def explicit_tables(d, result):
    """Replay all positive-probability branches; no inferred decision or rounding."""
    from fractions import Fraction as F
    from independent_exact_checker import rat, out, need
    v=result["variables"]; T=d["T"]
    need(1<=T<=256 and d["holding_cost"]==1, "Unsupported horizon or holding cost")
    U,b,x0,mu=map(rat,(d["U"],d["b"],d["x_0"],d["mu"]))
    policy={};law={}
    curves=v.get("policy",v.get("policy_table"))
    distributions=v.get("conditional_distributions",v.get("conditional_demand_table"))
    mode="upper" if isinstance(curves,dict) else "lower"
    for n in range(1,T+1):
        if mode=="upper":
            p=curves[str(n)];q=distributions[str(n)]
            need("m<=mean_max" in v["rules"]["action"] and "x=max(y,order_up_to)" in v["rules"]["action"]
                 and "x<=stock_max" in v["rules"]["demand"] and "m<=high" in v["rules"]["demand"],"Unrecognized table convention")
            policy[n]=[(rat(row["mean_max"]),rat(row["order_up_to"])) for row in p]
            law[n]=[(rat(row["stock_max"]),rat(row["high"])) for row in q]
            need(all(rat(row["low"])==0 for row in q),"Nonzero lower atom")
        elif "policy_table" in v:
            p=curves[n-1];q=distributions[n-1]
            need(p["remaining"]==q["remaining"]==n and rat(q["demand_low"])==0,"Wrong table horizon or low atom")
            need("q<=mean_upper[i]" in v["rules"]["policy"] and "x=max(y,order_up_to[i])" in v["rules"]["policy"]
                 and "stock_lower[i]<=x" in v["rules"]["conditional_demand"],"Unrecognized table convention")
            policy[n]=list(zip(map(rat,p["mean_upper"]),map(rat,p["order_up_to"]),strict=True))
            law[n]=list(zip(map(rat,q["stock_lower"]),map(rat,q["demand_high"]),strict=True))
        else:
            need("q<=mean_upper" in v["policy_rule"] and "x=max(y,base_stock)" in v["policy_rule"]
                 and "last row" in v["distribution_rule"] and "stock_lower<=x<=stock_upper" in v["distribution_rule"],"Unrecognized table convention")
            p=[r for r in curves if r["remaining"]==n];q=[r for r in distributions if r["remaining"]==n]
            policy[n]=[(rat(r["mean_upper"]),rat(r["base_stock"])) for r in p]
            law[n]=[(rat(r["stock_lower"]),rat(r["upper_atom"])) for r in q]
            need([rat(r["stock_upper"]) for r in q]==[a for a,h in law[n][1:]]+[U],"Conditional support coverage")
        # Match the full base-stock function to Theorem 3 on every cell,
        # including m=0 and the closed endpoint m=U.
        def A(i,j):
            r=U
            for k in range(j+1,i):
                r*=F(k)/(k+b)
            return r if j<i else U*(b+i)/i
        need(policy[n]==[(A(n+1,j),A(n,j)*j/(b+n)) for j in range(n+1)],"Uncertified base-stock function")
        bounds=[a for a,h in law[n]]
        need(bounds and sorted(set(bounds))==bounds and min(bounds)>=0 and max(bounds)<=U
             and all(0<h<=U for a,h in law[n]) and (bounds[0]==0 if mode=="lower" else bounds[-1]==U),
             "Incomplete demand cells")
    def atoms(row):
        return sorted((rat(a["demand"]),rat(a["probability"])) for a in row)
    current={(): (x0,mu,F(1))}
    states=[];histories={};total=F(0)
    for t in range(T):
        nxt={};n=T-t
        for hist,(y,m,mass) in current.items():
            stock=max(y,next(b0 for end,b0 in policy[n] if m<=end))
            if t==0:need(stock==rat(v["x_1"]),"Initial policy mismatch")
            if mode=="upper":
                h=next(h for upper,h in law[n] if stock<=upper and m<=h)
            else:
                h=next(h for lower,h in reversed(law[n]) if lower<=stock)
            need(0<=m<=h and max(0,y)<=stock<=U,"Invalid conditional probability or stock")
            dist=[(a,p) for a,p in [(F(0),1-m/h),(h,m/h)] if p]
            histories[hist]=(mass,stock,stock-y,dist)
            states.append((t+1,y,m,stock,mass,dist))
            for a,p in dist:
                nxt[hist+(a,)]=(stock-a,a,mass*p)
                total+=mass*p*(b*max(0,a-stock)+max(0,stock-a))
        current=nxt
    if "paths" in v:
        paths=[(tuple(map(rat,a["demands"])),rat(a["probability"])) for a in v["paths"]]
        need(sorted(paths)==sorted((h,mass) for h,(y,m,mass) in current.items()),"Path measures differ")
    if "reachable_states" in v:
        visits=[(a["t"],rat(a["y"]),rat(a["q"]),rat(a["x"]),rat(a["mass"]),atoms(a["atoms"])) for a in v["reachable_states"]]
        need(sorted(visits)==sorted(states),"Reachable states disagree")
    if "positive_probability_histories" in v:
        visits=[(tuple(map(rat,a["history"])),(rat(a["probability"]),rat(a["x"]),rat(a["order"]),atoms(a["distribution"]))) for a in v["positive_probability_histories"]]
        need(sorted(visits)==sorted(histories.items()),"History decisions disagree")
    # Theorem 7 gives the exact extremal value at the initial state. The
    # candidate's own martingale must attain it, regardless of tie breaking.
    x=rat(v["x_1"])
    if x==U:bound=T*(U-mu)
    elif mu==0:bound=T*x
    else:
        k=next(j for j in range(-1,T-1) if A(T,j)<mu<=A(T,j+1))
        B=lambda j:A(T,j)*j/(b+T)
        if x<B(k+1):bound=-b*x+(b+T)*B(k+1)+(T*b-(b+1)*(k+1))*mu
        else:
            k=next(i for i in range(T) if B(i)<=x<B(i+1))
            bound=T*x-(b+T)*mu*x/A(T,k)+(T-k)*b*mu
    need(total==bound,"Martingale does not attain the extremal value")
    matches=rat(result["objective_exact"])==total and result.get("objective_value",float(total))==float(total)
    return dict(passed=matches,feasibility_passed=True,objective_verified=matches,
                objective_recomputed=float(total),objective_exact=out(total),optimality_passed=True,
                verification_scope="Exact base-stock tables, positive histories and Theorem 7 extremal cost",
                checked_histories=len(histories))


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
    if "adversary" not in result["variables"] and "x_1" in result["variables"]:
        return explicit_tables(data,result)
    theorem=check_policy(data, result)
    if theorem.get('passed') and data.get('metadata',{}).get('finite_model')=='theorem7_full_history_orders':
        detail=contingent_orders(data,result,result['history_policy'])
        theorem['evidence'].update(detail)
    return theorem
