import math,time
import numpy as np

def envelope(d,x,kind):
 # Minimum permissible separation between service reference departure times
 # for a connection from the opposite direction into x.
 n=d['n'];origin=d['short_sections'][x][0] if kind else 0
 end=d['short_sections'][1-x][1] if kind else n-1
 return d['offsets'][1-x][end]-d['offsets'][x][origin]+d['dwell'][x][origin]+d['turn_min']

def repair(d,starts,prio):
    # Replay compulsory saturated service. Repair numerical residuals by
    # projecting each OD vector to its box and exact mandatory boarding sum.
    startrows=np.asarray(starts)
    p=len(d['scenarios']);n=d['n'];k=len(starts[0]);C=d['capacity']
    arr=np.asarray([s['od_by_slot']for s in d['scenarios']])
    S=np.array(d['slot_edges']);over=[]
    for x in range(2):
        a,b=d['short_sections'][x]
        departure=startrows[x,:,None]+np.array(d['offsets'][x])
        frac=np.clip((departure[:,:,None]-S[:-1])/np.diff(S),0,1)
        fresh=np.diff(frac,axis=0,prepend=np.zeros((1,n,len(S)-1)))
        onboard=np.zeros((p,k,n))
        for i in range(n-1):
            onboard[:,:,i]=0.
            q=np.zeros((p,n))
            amount=np.einsum('ptz,jt->pjz',arr[:,x,:,i,:],fresh[:,i,:])
            for j in range(k):
                q+=amount[:,j,:]
                need=np.maximum(0,np.minimum(q.sum(axis=1),C-onboard[:,j,:].sum(axis=1)))
                for z in range(p):
                    v=q[z]
                    if v.sum()<=need[z]+1e-10:bvec=v.copy()
                    else:
                        y=prio.get((z,x,j,i))
                        if y is None:bvec=v*need[z]/max(v.sum(),1.e-9)
                        else:
                            bvec=np.clip(y,0.,v)
                            if bvec.sum()>need[z]:bvec*=need[z]/bvec.sum()
                            else:
                                more=np.maximum(0.,v-bvec)
                                if more.sum()>0:bvec+=more*min(1.,(need[z]-bvec.sum())/more.sum())
                            row=np.zeros((3,n));row[1]=bvec
                            if a<=i<b:
                                row[0,i+1:b+1]=bvec[i+1:b+1]
                                row[1,i+1:b+1]=0.
                            over.append(dict(scenario=z,direction=x,station=i,train=j,by_class=row.tolist()))
                    q[z]-=bvec
                    onboard[z,j]+=bvec
    return over

def build(d,st,prio):
    import model_constraints as mc,solver_repaired as sr
    n=d['n'];K=len(st[0]);pt=[[0]*K for x in range(2)]
    fleet,links,svc=sr.matching(d,st,pt)
    if fleet>d['fleet_limit']:return math.inf,None
    ex=repair(d,st,prio)
    peak='peak_day_boarding_layout'in d
    comp,dirs,_=mc.rail_batch(d,st,pt,'proportional',explicit=ex,trace=not peak)
    w=np.asarray(d['weights'])/sum(d['weights'])/np.asarray(d['normalizers'])
    costs=comp@w[:2]+w[2]*fleet
    obj=float(costs@np.array([s['probability'] for s in d['scenarios']]))
    plan=dict(departures=st,short_patterns=pt,services=svc,connections=links,fleet_used=fleet,
              boarding_rule='proportional',boarding_overrides=ex)
    if peak:r=dict(rail_boarding_plan=mc.pack_rail(plan),objective_value=obj)
    else:
        sols=[]
        for z,sc in enumerate(d['scenarios']):
            sols.append(dict(name=sc['name'],probability=sc['probability'],objective_value=float(costs[z]),
                         components=comp[z].tolist()+[fleet],directions=[dirs[x][z] for x in (0,1)]))
        r={**plan,'scenario_solutions':sols,'objective_value':obj}
    check=mc.check_solution(d,r)
    assert check['passed'],str(check)[:440]
    return max(obj,float(check['objective_recomputed']))+1.e-8,(r,check)

def improve(d,deadline,publish):
    import gurobipy as gp
    import solver_repaired as sr,model_constraints as mc
    G=gp.GRB
    assert d['slot_edges']==[0.,3600.,7200.]and d['load_ub']==1.
    n=d['n'];K=len(d['departure_bounds'][0]);C=d['capacity']
    T=C*d['load_lb'];P=len(d['scenarios'])
    assert P<=3
    times=[r.tolist()for r in sr.construct_departures(d)]
    pt=[[0]*K for x in range(2)]
    fleet,links,_=sr.matching(d,times,pt)
    assert fleet<=d['fleet_limit']
    w=np.asarray(d['weights'])/sum(d['weights'])/np.asarray(d['normalizers'])
    _,dirs,_=mc.rail_batch(d,times,pt,'proportional',trace=True)
    M=gp.Model('full_routes')
    M.Params.OutputFlag=0;M.Params.Threads=1;M.Params.Seed=3173158
    M.Params.DisplayInterval=30;M.Params.FeasibilityTol=1e-8;M.Params.IntFeasTol=1e-8
    M.Params.MIPGap=0.001;M.Params.MIPFocus=1
    departures={};switches={};vars_by={};splits={}
    def positive(t,lo,hi,val):
        if lo>=0:return t
        if hi<=0:return 0.
        y=M.addVar(lb=0.,ub=hi)
        a=float(val>0)
        b=M.addVar(lb=a,ub=a,vtype=G.BINARY);switches[len(switches)]=b
        M.addConstr(y>=t);M.addConstr(y<=hi*b);M.addConstr(y<=t-lo*(1-b))
        return y
    for x in range(2):
        bounds=d['departure_bounds'][x]
        for j,(lo,hi)in enumerate(bounds):
            lo=max(lo,bounds[0][0]+j*d['head_min']);hi=min(hi,bounds[-1][1]-(K-1-j)*d['head_min'])
            u=M.addVar(lb=lo,ub=hi)
            departures[x,j]=u
            if j:
                M.addConstr(u-departures[x,j-1]>=d['head_min'])
                M.addConstr(u-departures[x,j-1]<=d['head_max'])
            for i,offset in enumerate(d['offsets'][x][:-1]):
                q=u+offset;v=times[x][j]+offset
                b=positive(q-3600,lo+offset-3600,hi+offset-3600,v-3600)
                c=positive(q-7200,lo+offset-7200,hi+offset-7200,v-7200)
                splits[x,j,i]=((q-b)*(1/3600),(b-c)*(1/3600))
    for link in links:
        p,i=divmod(link['from'],K);q,j=divmod(link['to'],K)
        delta=departures[q,j]-departures[p,i]-envelope(d,q,0)
        M.addConstr(delta>=0.);M.addConstr(delta<=d['turn_max']-d['turn_min'])
    for z,sc in enumerate(d['scenarios']):
        for x in (0,1):
            od=np.array(sc['od_by_slot'][x])
            sat={(e['train'],e['station']):int(e['stranded_eligible']>1.e-7)for e in dirs[x][z]['events']}
            price=sc['probability']*1.e5
            prev={}
            for j in range(K):
                arrive=[[]for _ in range(n)]
                prior=0.
                for i in range(n-1):
                    full=sat[j,i]
                    h=M.addVar(lb=full,ub=full,vtype=G.BINARY);switches[len(switches)]=h
                    load=M.addVar(lb=0,ub=C)
                    slack=M.addVar(lb=0,ub=T,obj=price*w[0]*d['underload_weight']/C)
                    M.addConstr(load>=C*h)
                    M.addConstr(load+slack>=T)
                    f,g=splits[x,j,i]
                    local=[]
                    for target in range(i+1,n):
                        a,b=map(float,od[:,i,target])
                        if a+b==0:continue
                        v=M.addVar(ub=min(a+b,C))
                        zq=M.addVar(ub=a+b,obj=price*w[1])
                        M.addConstr(zq<=(a+b)*h)
                        # Variables store cumulative boardings via the
                        # previous queue. No historical proportions imposed.
                        if j:
                            fp,gp0=splits[x,j-1,i]
                            M.addConstr(zq+v==prev[i,target]+a*(f-fp)+b*(g-gp0))
                        else:M.addConstr(zq+v==a*f+b*g)
                        prev[i,target]=zq
                        arrive[target].append(v)
                        local.append((target,v))
                    vars_by[z,x,j,i]=local
                    M.addConstr(load==prior-gp.quicksum(arrive[i])+gp.quicksum(v for _,v in local))
                    prior=load
    M.update()
    best=math.inf
    for phase in (0,1):
        remaining=deadline-time.monotonic()-24
        if remaining<1:break
        M.Params.TimeLimit=min(remaining,max(25.,remaining*.35))if phase==0 else remaining
        M.optimize()
        if M.SolCount:
            start=[[round(departures[x,j].X,5) for j in range(K)]for x in range(2)]
            prio={}
            for key,ls in vars_by.items():
                line=np.zeros(n)
                for target,v in ls:line[target]=v.X
                prio[key]=line
            try:
                value,verified=build(d,start,prio)
                if value<best:
                    best=value;r,check=verified
                    publish(value,r)
            except Exception:
                pass
            if not phase:
                M.setAttr('Start',M.getVars(),M.getAttr('X',M.getVars()))
        if not phase:
            for b in switches.values():b.lb=0;b.ub=1
    return best
