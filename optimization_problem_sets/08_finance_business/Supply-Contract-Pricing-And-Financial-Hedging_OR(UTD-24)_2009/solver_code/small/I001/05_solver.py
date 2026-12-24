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
def solve(data,limit):
    p,a=financial_inputs(data);n=len(a)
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

