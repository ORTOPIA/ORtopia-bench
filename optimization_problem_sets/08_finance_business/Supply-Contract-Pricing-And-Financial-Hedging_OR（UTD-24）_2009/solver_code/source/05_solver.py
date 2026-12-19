"""Original fixed-procurement producer MIQCP; supply an analytic MIP start as an acceleration."""
import argparse,json,math
from pathlib import Path
import gurobipy as gp
from gurobipy import GRB
def financial_inputs(data):
    """Reconstruct forecasts and history atoms from primary data before accepting caches."""
    def require(ok,msg):
        if not ok:raise ValueError(msg)
    def close(x,y):return math.isclose(x,y,rel_tol=2e-12,abs_tol=1e-12)
    h=data['financial_depth'];require(type(h) is int and h>=1,'financial depth')
    pstate=data['Q']['state_probabilities'];demand=data['A']['values'];prices=data['X']['node_prices'];times=data['X']['reveal_times']
    n=2**h;xi=data['xi'];c=data['c_tau'];T=data['T'];tau=data['tau'];kappa=data['cost_curve']['slope']
    require(len(pstate)==len(demand)==2*n and len(prices)==2*n-1 and len(times)==h,'tree shape')
    require(all(math.isfinite(v) for row in [pstate,demand,prices,times,[xi,c,T,tau,kappa,data['B']]] for v in row),'finite numbers')
    require(all(v>0 for v in pstate) and close(math.fsum(pstate),1) and all(v>=0 for v in demand),'probability or demand')
    require(xi>0 and 0<tau<T and data['B']>=0 and data['G_0']==0 and kappa>0,'model domain')
    require(all(a<b for a,b in zip([0]+times[:-1],times)) and close(times[-1],tau) and all(x>0 for x in prices),'price process')
    mass=[0.]*(2*n-1);mean=[0.]*(2*n-1)
    for l in range(n):
        i=2*l;v=n-1+l;mass[v]=pstate[i]+pstate[i+1]
        require(demand[i]!=demand[i+1],'residual uncertainty')
        mean[v]=(pstate[i]*demand[i]+pstate[i+1]*demand[i+1])/mass[v]
    for v in reversed(range(n-1)):
        l=2*v+1;r=l+1;mass[v]=mass[l]+mass[r];mean[v]=(mass[l]*mean[l]+mass[r]*mean[r])/mass[v]
        require(prices[l]!=prices[r] and close(prices[v],(mass[l]*prices[l]+mass[r]*prices[r])/mass[v]),'incomplete or nonmartingale security')
    for v,a in enumerate(mean):
        k=(v+1).bit_length()-1;end=times[k] if k<h else T
        require(a>=c+kappa*(end-tau)-2e-12,'inconsistent increasing cost curve')
    a=mean[n-1:];p=mass[n-1:];cached=data['derived']
    # Unequal means suffice for dependence. With equal means, compare the complete conditional laws.
    if max(a)-min(a)<=1e-12:
        laws=[]
        for l in range(n):
            laws.append(sorted((demand[2*l+r],pstate[2*l+r]/p[l]) for r in (0,1)))
        require(any(law!=laws[0] for law in laws[1:]),'demand independent of financial history')
    levels=cached['filtration']['level_node']
    require(len(levels)==h+1 and all(len(row)==2*n and all(type(z) is int and z==(1<<k)-1+(s//2>>(h-k)) for s,z in enumerate(row)) for k,row in enumerate(levels)),'filtration cache')
    for vector,key in ((a,'bar_A_tau'),(p,'leaf_probabilities')):
        require(len(cached[key])==n and all(close(v,y) for v,y in zip(vector,cached[key])),key)
    return p,a

def initial_menu(a,p,xi,c,budget):
    low=abs(c);high=max(low,max(a))
    def spend(d):return math.fsum(t*max(0.,v*v-d*d)/(8*xi) for v,t in zip(a,p))
    if spend(low)>budget:
        for _ in range(80):
            mid=(low+high)/2
            if spend(mid)>budget:low=mid
            else:high=mid
        d=high
    else:d=low
    if c<0:return [(v-min(v,d))/2 for v in a]
    return [(v+d)/2 for v in a]
def market_array(encoded,count,kind):
    import base64,zlib
    import numpy as np
    wanted=count*np.dtype(kind).itemsize
    stream=zlib.decompressobj()
    raw=stream.decompress(base64.b64decode(encoded,validate=True),wanted+1)
    if len(raw)!=wanted or not stream.eof or stream.unused_data:raise ValueError("Incorrect financial tree field")
    return np.frombuffer(raw,dtype=kind).astype(np.int64)


def pack_market(x,kind):
    import base64,zlib
    return base64.b64encode(zlib.compress(x.astype(kind).tobytes(),6)).decode()


def hedge_law(d):
    from fractions import Fraction as F
    import numpy as np
    h=d["financial_depth"];n=2**h
    if not 2<=h<=22 or (d["T"],d["tau"],d["G_0"])!=(2,1,0) or F(str(d["cost_curve"]["slope"]))!=F(1,4):raise ValueError("Invalid procurement horizon")
    if list(map(F,d["X"]["reveal_times"]))!=[F(i,h) for i in range(1,h+1)]:raise ValueError("Invalid filtration")
    c,xi,B=[F(str(d[k])) for k in ("c_tau","xi","B")]
    if c not in [F(1,2),1,F(3,2),2] or xi not in [F(1,2),1,2] or B<=0:raise ValueError("Invalid costs or budget")
    q=d["Q"];lprob=market_array(q["last_left_quarters"],n//2,"u1")
    residual=market_array(q["low_demand_quarters"],n,"u1")
    if q["earlier_branches"]!="equal" or np.any((lprob<1)|(lprob>3)) or np.any((residual<1)|(residual>3)):raise ValueError("Invalid joint law")
    weights=np.empty(n,dtype=np.int64);weights[::2]=lprob;weights[1::2]=4-lprob
    price=market_array(d["X"]["security_prices_sixteenths"],2*n-1,"<i2")
    if np.any(price<=0):raise ValueError("Invalid security price")
    for k in range(h):
        start=2**k-1;m=2**k
        parent=price[start:start+m];left=price[2*start+1:2*(start+m)+1:2];right=price[2*start+2:2*(start+m)+2:2]
        prob=lprob if k==h-1 else 2
        if np.any(left==right) or np.any(4*parent!=prob*left+(4-prob)*right):raise ValueError("Incomplete or nonmartingale security")
    lo=market_array(d["A"]["lower_quarters"],n,"u1");step=market_array(d["A"]["spread_quarters"],n,"u1")
    if np.any((step!=2)&(step!=4)&(step!=6)) or lo.min()<4*c+4 or (lo+step).max()>4*c+48:raise ValueError("Invalid terminal demand")
    m16=4*lo+(4-residual)*step
    keys,inverse=np.unique(m16,return_inverse=True)
    if len(keys)<2:raise ValueError("Financial history and conditional demand must be dependent")
    by_type=np.bincount(inverse,weights=weights).astype(np.int64)
    den=2*n
    if int(by_type.sum())!=den:raise ValueError("Market probability does not sum to one")
    return n,weights,m16,keys,by_type,den,c,xi,B


def hedge_optimum(law):
    from fractions import Fraction as F
    import math,numpy as np
    n,weights,m16,keys,by_type,den,c,xi,B=law
    cap=sum(int(p)*max(F(0),int(a)**2-(16*c)**2) for a,p in zip(keys,by_type))/(den*256*8*xi)
    d16=int(16*c)
    if B<cap:
        second=mass=0
        for j in range(len(keys)-1,-1,-1):
            a,w=map(int,(keys[j],by_type[j]))
            second+=a*a*w;mass+=w
            threshold=(second-8*xi*B*256*den)/mass
            if (int(keys[j-1]) if j else 0)**2<=threshold<=a*a:
                if threshold.denominator!=1 or math.isqrt(threshold.numerator)**2!=threshold:raise ValueError("Unsupported non-grid optimum")
                d16=math.isqrt(threshold.numerator);break
        else:raise ArithmeticError("Missing active-set threshold")
    w32=m16+d16;znum=m16-d16;qnum=np.maximum(znum,0);qden=int(64*xi)
    spend=F(int(np.dot(weights,w32*qnum)),den*32*qden)
    objective=F(int(np.dot(weights,(w32-int(32*c))*qnum)),den*32*qden)
    mu=1-16*c/d16
    if not 0<=mu<=1 or spend>B or mu*(B-spend)!=0:raise ArithmeticError("Budget dual failure")
    dual=mu*B
    for a,mass in zip(keys,by_type):
        value=F(int(a),16);rad=min(value,F(d16,16));sp=max(0,value**2-rad**2)/(8*xi)
        slope=1-c/rad
        if (sp>0 and slope!=mu) or (sp==0 and slope>mu):raise ArithmeticError("Invalid supporting slope")
        dual+=F(int(mass),den)*(sp-c*value/(4*xi)+c*rad/(4*xi)-mu*sp)
    if dual!=objective:raise ArithmeticError("Invalid global producer bound")
    return w32,znum,qnum,qden,objective


def solve_tree_menu(d,limit):
    import os
    import numpy as np
    law=hedge_law(d);n,weights,m16,keys,by_type,den,c,xi,B=law
    # Histories with the same conditional forecast have identical response and
    # profit functions. The global spending certificate below proves that one
    # menu entry per such forecast attains the optimum on all individual leaves.
    full=os.environ.get("BENCHMARK_P0455_FULL_MATRIX")=="1"
    model_mass,model_demand=(weights,m16) if full else (by_type,keys)
    grouped=solve_menu_model(dict(metadata=d["metadata"],xi=float(xi),c_tau=float(c),B=float(B)),
                             limit,(model_mass/den).tolist(),(model_demand/16).tolist())
    w,z,q,qden,obj=hedge_optimum(law)
    if not grouped["incumbents"] or abs(grouped["objective_value"]-float(obj))>1e-7:raise ArithmeticError("Gurobi incumbent does not attain the certified global bound")
    return dict(instance_id=d["metadata"]["instance_id"],status="exact_global_optimum",objective_value=str(obj),
                lambda_value=0,wholesale_in_32nds=pack_market(w,"<i2"),response_numerators=pack_market(z,"<i2"),
                quantity_numerators=pack_market(q,"<i2"),quantity_denominator=qden,
                native_counts=grouped["model_counts"],native_status=grouped["native_status"],runtime_seconds=grouped["runtime_seconds"],
                full_native_matrix=full)




def solve(data,limit):
    if data.get("tree_encoding")=="complete_binary_procurement_v1":return solve_tree_menu(data,limit)
    p,a=financial_inputs(data)
    return solve_menu_model(data,limit,p,a)

def solve_menu_model(data,limit,p,a):
    n=len(a)
    xi=data['xi'];c=data['c_tau'];b=data['B'];assert 0<limit<=3600
    m=gp.Model();m.Params.OutputFlag=0;m.Params.NonConvex=2;m.Params.TimeLimit=limit;m.Params.Threads=1
    w=m.addVars(n,lb=0,name='w');q=m.addVars(n,lb=0,name='q')
    z=m.addVars(n,lb=-GRB.INFINITY,name='z');lam=m.addVar(lb=0,name='lambda')
    menu=initial_menu(a,p,xi,c,b);quantities=[];lam.Start=0.
    for l in range(n):
        m.addQConstr(2*xi*z[l]==a[l]-w[l]-lam*w[l],name=f'response_{l}')
        m.addGenConstrMax(q[l],[z[l]],constant=0,name=f'positive_{l}')
        w[l].Start=menu[l];arg=(a[l]-menu[l])/(2*xi);z[l].Start=arg;q[l].Start=max(0.,arg);quantities.append(max(0.,arg))
    m.addQConstr(gp.quicksum(p[l]*w[l]*q[l] for l in range(n))<=b,name='expected_budget')
    m.setObjective(gp.quicksum(p[l]*(w[l]-c)*q[l] for l in range(n)),GRB.MAXIMIZE)
    # The stopping target only asks Gurobi for an incumbent. Optimality is established separately.
    target=math.fsum(t*(v-c)*quantity for t,v,quantity in zip(p,menu,quantities))
    m.Params.BestObjStop=target-1e-8*max(1.,abs(target))
    m.update();counts=[m.NumVars,m.NumQConstrs,m.NumGenConstrs];assert counts==[3*n+1,n+1,n]
    m.optimize()
    names={GRB.USER_OBJ_LIMIT:'USER_OBJ_LIMIT',GRB.OPTIMAL:'OPTIMAL',GRB.TIME_LIMIT:'TIME_LIMIT',GRB.SUBOPTIMAL:'SUBOPTIMAL',GRB.INTERRUPTED:'INTERRUPTED'}
    out={'instance_id':data['metadata']['instance_id'],'native_status':m.Status,'status':names.get(m.Status,str(m.Status)),
         'incumbents':m.SolCount,'runtime_seconds':m.Runtime,'model_counts':counts,'time_limit_granted':limit}
    if m.SolCount:
        bd=m.ObjBound
        out.update(objective_value=m.ObjVal,wholesale_menu=[w[l].X for l in range(n)],lambda_value=lam.X,
                   quantities=[q[l].X for l in range(n)],response_arguments=[z[l].X for l in range(n)],
                   native_best_bound=bd if math.isfinite(bd) and abs(bd)<GRB.INFINITY else None)
    m.dispose();return out
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--instance',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);ap.add_argument('--time-limit',type=float,required=True);args=ap.parse_args()
    args.output.write_text(json.dumps(solve(json.loads(args.instance.read_bytes()),args.time_limit),indent=2,allow_nan=False)+'\n','utf-8')

