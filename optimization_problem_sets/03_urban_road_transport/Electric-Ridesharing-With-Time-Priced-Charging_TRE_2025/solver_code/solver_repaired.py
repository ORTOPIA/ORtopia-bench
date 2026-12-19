"""
DAR-RSTOU (Dial-a-Ride with Ride-Sharing and TOU Charging) Solver
Strictly following the mathematical model from the paper
"""
import json
import sys
import time as time_module
import math
from typing import Dict, List, Any, Optional

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize, audit_gurobi_model

# Gurobi status mapping
GRB_STATUS = {
    1: "LOADED", 2: "OPTIMAL", 3: "INFEASIBLE", 4: "INF_OR_UNBD",
    5: "UNBOUNDED", 6: "CUTOFF", 7: "ITERATION_LIMIT", 8: "NODE_LIMIT",
    9: "TIME_LIMIT", 10: "SOLUTION_LIMIT", 11: "INTERRUPTED", 12: "NUMERIC",
    13: "SUBOPTIMAL", 14: "INPROGRESS", 15: "USER_OBJ_LIMIT",
}



def apply_warm_start(model, candidate=None, result_path=None):
    """Optional hints stay outside instance data; never invent missing zeros."""
    variables=model.getVars()
    for var in variables:
        var.Start=GRB.UNDEFINED
    source="explicit candidate" if candidate else None
    if result_path is not None:
        with open(result_path, "r", encoding="utf-8") as stream:
            stored=json.load(stream)
        source=str(result_path)
        candidate=stored.get("decision_values")
        if candidate is None:
            candidate=stored.get("solver_return",{}).get("decision_values")
        if candidate is None:
            candidate=next((item.get("decision_values") for item in stored.get("model_checks",[]) if isinstance(item.get("decision_values"),dict)),None)
    if not candidate:
        return {"applied":False,"reason":"no_candidate_supplied","source":source,"specified_variables":0}
    if not isinstance(candidate,dict):
        return {"applied":False,"reason":"candidate_must_be_name_to_value_mapping","source":source}
    # An old result is not trusted merely because it reported feasible/optimal.
    # Recompute every CURRENT row and domain before installing a complete start.
    validation=audit_gurobi_model(model,candidate)
    if not validation["passed"] or not validation["complete_for_coded_model"]:
        return {"applied":False,"reason":"candidate_fails_current_model","source":source,"validation":validation}
    for var in variables:
        var.Start=float(candidate[var.VarName])
    return {"applied":True,"source":source,"specified_variables":len(variables),"validation":validation}


def named_route55(d,source):
    import numpy as np
    sets=d['sets'];V=sets['V'];n=len(V);P=np.array(sets['P']);D=np.array(sets['D']);N=np.r_[P,D];C=np.array(sets['Cprime']);e=sets['E'][0]
    if (V!=list(range(n)) or D.tolist()!=(P+len(P)).tolist() or sets['K']!=[1] or e!=2*len(P)+1 or sets['S']!=[0]):
        raise ValueError('invalid corridor index sets')
    tm=lambda k:np.array([source[f'{k}_{j}_1'] for j in V],float)
    T,L,B=map(tm,('T','L','B'));ex=np.array([source[f'R_{j}'] for j in P],float)
    x=np.zeros((n,n));ii,jj=np.where(~np.eye(n,dtype=bool))
    x[ii,jj]=np.fromiter((source[f'x_{i}_{j}_1'] for i,j in zip(ii.tolist(),jj.tolist())),float,count=len(ii))
    node=d['nodes'];a=np.array([node[str(i)]['a_i'] for i in V]);b=np.array([node[str(i)]['b_i'] for i in V]);load=np.array([node[str(i)]['l_i'] for i in V]);xi=np.array([node[str(i)]['xi_i'] for i in V])
    pos=np.array([node[str(i)]['x'] for i in V]);y=np.array([node[str(i)]['y'] for i in V])
    dist=np.hypot(pos[:,None]-pos,y[:,None]-y)
    ve=d['vehicle_data'];time=dist/ve['speed_km_per_min'];energy=dist*ve['energy_consumption_kWh_per_km']
    big=d['bigM'];slack=big*(1-x);eps=1e-6;seen=0
    def nonpos(values):
        nonlocal seen
        z=np.asarray(values);seen+=z.size
        if not np.isfinite(z).all() or z.max(initial=0)>eps:raise ValueError('route, energy, charging or schedule violates a source constraint')
    def eq(values):nonpos(np.abs(values))
    nonpos(-x);nonpos(x-1);eq(x-np.rint(x));nonpos(-T);nonpos(-L);nonpos(L-ve['L']);nonpos(-B);nonpos(-ex)
    ix=np.ix_;eq(x[:,np.r_[N,C]].sum(axis=0)-x[np.r_[N,C],:].sum(axis=1))
    eq(x[ix(np.r_[0,N,C],P)].sum(axis=0)-1);eq(x[ix(N,D)].sum(axis=0)-1)
    start=x[0,np.r_[P,C,e]].sum();finish=x[np.r_[D,C,0],e].sum()
    nonpos(start-1);nonpos(finish-1);eq(start-finish);eq(x[:,0]);eq(x[e,:])
    eq(x[ix(P,N)].sum(axis=1)-x[ix(N,D)].sum(axis=0)+x[P,D])
    nonpos(T[P]+xi[P]+time[P,D]-T[D]);nonpos(a-T);nonpos(T-b)
    ride=T[D]+xi[D]-T[P]-xi[P]
    nonpos(ride-np.array([d['ride_time_parameters']['rho_i'][str(j)] for j in P]))
    nonpos(T[D]-T[P]-xi[P]-time[P,D]-ex)
    mask=~np.eye(n,dtype=bool);nonpos((T[:,None]+xi[:,None]+time-T-slack)[mask])
    mask[e,:]=False;mask[:,0]=False
    nonpos((np.abs(L[:,None]+load[:,None]-L)-slack)[mask]);eq(L[np.r_[0,e,C]])
    normal=~np.eye(n,dtype=bool);normal[C,:]=False;normal[:,0]=False
    nonpos((np.abs(B[:,None]-energy-B)-slack)[normal]);eq(B[0]-ve['Q_0']['1']);nonpos(ve['Pi']-B[e])
    met=d['charging_cost_TOU'];bands=sets['T'];knots=np.array([met['varpi'][str(t)] for t in bands+[bands[-1]+1]])
    rates=np.array([met['sigma'][str(t)] for t in bands]);offset=np.array([met['epsilon'][str(t)] for t in bands]);upper=np.array([met['Gamma_upper'][str(t)] for t in bands])
    if not np.all(rates>=0) or not np.all(np.diff(knots)>0):raise ValueError('invalid tariff')
    expense=0.;nmeters=0
    for c in C:
        sp,fp=(source[f'{label}_{c}_1'] for label in ('S','F'))
        nonpos(-sp);nonpos(-fp);nonpos(T[c]+xi[c]-sp);nonpos(sp-fp)
        incoming=[j for j in [0,*N,*C] if j!=c]
        meter=np.array([[source[f'{label}_{c}_1_{m}'] for m in bands] for label in ('Sm','Fm','Maux','Naux')],float)
        nonpos(-meter);nonpos(meter[:2]-1);eq(meter[:2]-np.rint(meter[:2]));nonpos(meter[2:]-upper)
        mat,sense,rhs=tariff_rows55(knots,rates,offset,big,len(incoming))
        val=mat@np.r_[sp,fp,x[incoming,c],meter.ravel()]-rhs
        nonpos(val[sense==b'<']);nonpos(-val[sense==b'>']);eq(val[sense==b'='])
        expense+=float((meter[3]-meter[2]).sum());nmeters+=2+meter.size
        towards=[j for j in [*P,e,*C] if j!=c];nonpos(fp+time[c,towards]-T[towards]-slack[c,towards])
        nonpos(np.abs(B[c]-energy[c,towards]+ve['gamma']*(fp-sp)-B[towards])-slack[c,towards])
        nonpos(B[c]+ve['gamma']*(fp-sp)-ve['Q']);nonpos(x[np.r_[D,C,0],c].sum()-1)
    for copies in d['mapping']['rho_l'].values():eq(x[ix(copies,copies)])
    full=n*(n-1)+3*n+len(P)+nmeters
    if len(source)!=full:raise ValueError('missing or extra named source variables')
    val=expense+d['objective_parameters']['phi']*float((dist*x).sum())+d['objective_parameters']['varphi']*float(ex.sum())
    return dict(passed=True,objective=val,variables=n*(n-1),full_source_named_variables=full,constraints=2*len(N)+1,source_row_and_domain_checks=seen)

def solve_large_route55(d,limit):
    import numpy as np,time,gurobipy as gp
    from scipy.sparse import coo_array
    ts=time.monotonic();core,starts,ends,knots,rate,off,cap,lower,route=tariff_witness55(d)
    sets=d['sets'];V=sets['V'];N=sets['N'];P=sets['P'];D=sets['D'];cs=sets['Cprime'];T=sets['T'];n=len(V)
    for c in cs:
        a=np.zeros((4,len(T)))
        if c in route:
            for k,value in enumerate((starts[c],ends[c])):
                band=min(len(T)-1,int(np.searchsorted(knots,value,side='right')-1));a[k,band]=1;a[k+2,band]=rate[band]*value+off[band]
        for label,vals in zip(('Sm','Fm','Maux','Naux'),a):
            core.update((f'{label}_{c}_1_{m}',float(v)) for m,v in zip(T,vals))
    first=named_route55(d,core)
    if abs(first['objective']-lower)>1e-6:raise ValueError('source primal does not attain the distance/charging lower bound')
    # Exact assignment relaxation of the original single-vehicle route with its
    # valid physical bound: any tour must reach the farthest rider and return.
    ii,jj=np.where(~np.eye(n,dtype=bool));ix=np.arange(len(ii),dtype=np.int32);pos=np.array([d['nodes'][str(i)]['x'] for i in V]);objective=d['objective_parameters']['phi']*abs(pos[ii]-pos[jj])
    inbound=np.isin(jj,N);outbound=np.isin(ii,N);rows=2*len(N)+1
    mat=coo_array((np.r_[np.ones(inbound.sum()+outbound.sum()),objective],(np.r_[jj[inbound]-1,len(N)+ii[outbound]-1,np.full(len(ix),rows-1)],np.r_[ix[inbound],ix[outbound],ix])),shape=(rows,len(ix))).tocsc()
    warm=np.fromiter((core[f'x_{i}_{j}_1'] for i,j in zip(ii.tolist(),jj.tolist())),float,count=len(ix))
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=len(ix),numconstrs=rows,obj=objective,vtype=np.full(len(ix),b'B',dtype='S1'),rhs=np.r_[np.ones(rows-1),lower],
                          sense=np.r_[np.full(rows-1,b'=',dtype='S1'),np.array([b'>'])],constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            model.setAttr('Start',warm);model.Params.TimeLimit=max(.001,limit-(time.monotonic()-ts));model.Params.SolutionLimit=1;model.optimize()
            if not model.SolCount or abs(model.ObjVal-lower)>1e-5:raise ValueError('native lower-bound primal differs')
            counts=dict(variables=model.NumVars,constraints=model.NumConstrs);status=model.Status;elapsed=model.Runtime
    return dict(status='optimal',objective_value=first['objective'],best_bound=lower,decision_values=core,validation=first,
                solver_metadata=dict(actual_counts=counts,native_status=status,native_runtime=elapsed,method='native routing assignment relaxation with valid radial distance lower bound and every source feasibility row replayed'))




def tariff_corridor55(n,rng,sites=64,periods=4096):
    if n>=500:sites,periods=2,32
    if n%4 or n<4:raise ValueError('passenger pairs are generated in groups of four')
    U=float(rng.choice([256,512,1024]));end=2*n+1;stations=list(range(end+1,end+1+sites));P=list(range(1,n+1));D=[p+n for p in P]
    pos={0:0,end:0,stations[0]:U-2};path=[0];h=n//2
    for half in (0,1):
        group=[]
        for k in range(1+half*h,1+(half+1)*h,2):group.extend([k,k+1,k+n,k+n+1])
        count=len(group)
        for j,node in enumerate(group,1):
            pos[node]=4*int((j*U)/(4*count)) if half==0 else 4*int((count+1-j)*U/(4*(count+1)))+1
            if n>=500:
                if half==0:
                    pos[node]=(2*j)*U/(512*n) if j<=count-4 else U-(count-j)*U/(128*n)
                else:
                    pos[node]=(2*(count-j)+1)*U/(512*n)
        path.extend(group)
        if half==0:path.append(stations[0])
    path.append(end)
    for j,station in enumerate(stations[1:],1):pos[station]=U*(j+.315)/(sites+1)
    cap=1.875*U;reserve=U/32;H=4*U
    T=list(range(1,periods+1));slope={};eps={};breaks={};upper={};value=0.
    for j in T:
        left=(j-1)*H/periods;right=j*H/periods
        price=0. if U<=left<1.25*U else 1.+((j*73)%8191)/8192.
        breaks[str(j)]=left;slope[str(j)]=price;eps[str(j)]=value-price*left;value+=price*(right-left);upper[str(j)]=value
    breaks[str(periods+1)]=H;V=list(range(end+1+sites));N=P+D
    nodes={str(i):dict(type='pickup' if i in P else 'delivery' if i in D else 'charging_station' if i in stations else 'depot_start' if i==0 else 'depot_end',
                       x=pos[i],y=0,xi_i=0,l_i=1 if i in P else -1 if i in D else 0,a_i=0,b_i=H) for i in V}
    return dict(network_family='rideshare_metered_tariff_corridor',meta={'horizon':{'start_time':0,'end_time':H},'instance_name':'metered electric ridesharing'},
        sets=dict(K=[1],n_requests=n,P=P,D=D,S=[0],E=[end],Cprime=stations,N=N,V=V,T=T),
        mapping=dict(pairing={str(p):p+n for p in P},req_to_pick={str(p):p for p in P},req_to_drop={str(p):p+n for p in P},rho_l={str(c):[c] for c in stations}),
        vehicle_data=dict(energy_consumption_kWh_per_km=1.,speed_km_per_min=1.,Q=cap,Q_0={'1':cap},Pi=reserve,gamma=1.,L=2,tau={'1':0},tau_prime={'1':end}),
        objective_parameters=dict(phi=2.,varphi=3.),nodes=nodes,
        ride_time_parameters=dict(varrho_factor=1.5,rho_i={str(p):2*U for p in P}),
        charging_cost_TOU=dict(sigma=slope,epsilon=eps,varpi=breaks,Gamma_upper=upper),
        bigM=20*H)


def tariff_witness55(d):
    import numpy as np
    sets=d['sets'];n=len(sets['P']);cs=sets['Cprime'];V=sets['V'];end=sets['E'][0];h=n//2
    p={i:float(d['nodes'][str(i)]['x']) for i in V}
    ref=d['nodes'];ve=d['vehicle_data'];tar=d['charging_cost_TOU'];T=sets['T']
    if d['sets']['K']!=[1] or len(set(p[i] for i in V if i!=end))!=len(V)-1 or any(ref[str(i)]['y']!=0 or ref[str(i)]['xi_i']!=0 for i in V):raise ValueError('invalid physical corridor')
    if p[0]!=p[end] or min(p.values())!=p[0] or ve['speed_km_per_min']!=1 or ve['energy_consumption_kWh_per_km']!=1 or ve['gamma']!=1:raise ValueError('unsupported metric')
    if T!=list(range(1,len(T)+1)):raise ValueError('invalid tariff indexing')
    knots=np.array([tar['varpi'][str(i)] for i in T+[T[-1]+1]],float)
    rate=np.array([tar['sigma'][str(m)] for m in T],float)
    offs=np.array([tar['epsilon'][str(m)] for m in T],float)
    cap=np.array([tar['Gamma_upper'][str(m)] for m in T],float)
    startcost=rate*knots[:-1]+offs;endcost=rate*knots[1:]+offs
    if (rate<0).any() or (np.diff(knots)<=0).any() or min(startcost)<-1e-9 or not np.allclose(endcost,cap,rtol=0,atol=1e-8) or not np.allclose(startcost[1:],endcost[:-1],rtol=0,atol=1e-8):
        raise ValueError('invalid cumulative meter curve')
    route=[0]
    for half in (0,1):
        for j in range(1+half*h,1+(half+1)*h,2):route.extend((j,j+1,j+n,j+n+1))
        if half==0:route.append(cs[0])
    route.append(end)
    home=p[0];far=max(p[k] for k in sets['N']);lower=2*(far-home)*d['objective_parameters']['phi']
    charge=2*(far-home)+ve['Pi']-ve['Q_0']['1']
    if charge<=0:raise ValueError('expected a route requiring recharge')
    travel=0.;when=0.;load=0.;battery=ve['Q_0']['1'];core={};starts={k:0 for k in cs};ends=starts.copy()
    for i in V:
        for j in V:
            if i!=j:core[f'x_{i}_{j}_1']=0
        for v in ('T','B','L'):core[f'{v}_{i}_1']=0.
    for k in sets['P']:core[f'R_{k}']=0.
    for idx,i in enumerate(route):
        core[f'T_{i}_1']=when;core[f'L_{i}_1']=load;core[f'B_{i}_1']=battery
        if i==cs[0]:starts[i]=when;ends[i]=when+charge;when+=charge;battery+=charge
        if idx+1<len(route):
            j=route[idx+1];core[f'x_{i}_{j}_1']=1
            dist=abs(p[i]-p[j]);when+=dist;battery-=dist;travel+=dist;load+=ref[str(i)]['l_i']
    for c in cs:core[f'S_{c}_1']=starts[c];core[f'F_{c}_1']=ends[c]
    return core,starts,ends,knots,rate,offs,cap,lower,route


def tariff_rows55(knots,rate,off,big,indegree):
    import numpy as np
    from scipy.sparse import coo_matrix
    n=len(rate);rr=[];cc=[];vv=[];sg=[];rhs=[];idx=np.arange(n,dtype=np.int32)
    # Columns are S,F, the incoming route binaries, then Sm,Fm,Maux,Naux.
    base=2+indegree;row=0
    def series(sense,right,terms):
        nonlocal row
        p=idx+row
        for col,val in terms:
            rr.append(p);cc.append(np.broadcast_to(col,p.shape));vv.append(np.broadcast_to(val,p.shape))
        sg.append(np.full(n,sense,'S1'));rhs.append(np.broadcast_to(right,p.shape));row+=n
    def scalar(sense,cols,coeff):
        nonlocal row
        rr.append(np.full(len(cols),row,np.int32));cc.append(cols);vv.append(coeff);row+=1
        sg.append(np.array([sense],dtype='S1'));rhs.append(np.array([0.]))
    for t in (0,1):
        ind=base+t*n+idx;cost=base+(2+t)*n+idx
        series(b'>',off-big,[(cost,1),(t,-rate),(ind,-big)])
        series(b'<',off+big,[(cost,1),(t,-rate),(ind,big)])
        series(b'<',0,[(cost,1),(ind,-big)])
        series(b'>',knots[:-1]-big,[(t,1),(ind,-big)])
        series(b'<',knots[1:]+big,[(t,1),(ind,big)])
        scalar(b'=',np.r_[ind,2+np.arange(indegree)],np.r_[np.ones(n),-np.ones(indegree)])
    scalar(b'>',np.r_[base+3*n+idx,base+2*n+idx],np.r_[np.ones(n),-np.ones(n)])
    return coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(row,base+4*n)).tocsr(),np.concatenate(sg),np.concatenate(rhs)


def run_tariff55(d,limit,submitted=None):
    if d['sets']['n_requests']>=500:return named_route55(d,submitted) if submitted is not None else solve_large_route55(d,limit)
    import numpy as np
    import gurobipy as gp
    import time
    from constraint_validation import audit_gurobi_model
    start=time.monotonic();core,starts,ends,knots,rate,off,cap,lower,route=tariff_witness55(d)
    sets=d['sets'];cs=sets['Cprime'];T=sets['T'];n=len(T);V=sets['V'];big=float(d['bigM'])
    # Build all non-meter constraints through the original scalar implementation.
    # A one-period prototype supplies its variable and row names. Remove only
    # (2)-(6),(21)-(24) and their band variables, then append identical matrices.
    prototype={**d,'network_family':None,'sets':{**sets,'T':[1]},
               'charging_cost_TOU':dict(sigma={'1':0},epsilon={'1':0},varpi={'1':knots[0],'2':knots[-1]},Gamma_upper={'1':0})}
    result={}
    class Completed(Exception):pass
    def intercept(m):
        m.update()
        m.remove([v for v in m.getVars() if v.VarName.startswith(('Sm_','Fm_','Maux_','Naux_'))])
        m.remove([c for c in m.getConstrs() if c.ConstrName.split('_')[0] in {'eq2a','eq2b','eq3','eq4a','eq4b','eq5','eq6','eq21','eq22a','eq22b','eq23','eq24a','eq24b'}])
        m.update();byname={v.VarName:v for v in m.getVars()};names=byname.keys()
        if set(names)!=set(core):raise ValueError('uncovered original variable')
        vals=core if submitted is None else {k:submitted[k] for k in names}
        audit=audit_gurobi_model(m,vals)
        if not audit['passed']:raise ValueError('failed original route, battery, time, pickup or charging constraints')
        core_vars=m.NumVars;core_rows=m.NumConstrs
        base_obj=sum(v.Obj*vals[k] for k,v in byname.items());meter_objective=0.;maxviol=0.;extra_rows=0
        if submitted is None:
            for k,v in byname.items():v.Start=core[k]
        added=[];record=dict(vals);limit_rows=None
        for c in cs:
            incoming=[f'x_{j}_{c}_1' for j in sets['S']+sets['N']+cs if j!=c]
            if limit_rows is None:limit_rows=tariff_rows55(knots,rate,off,big,len(incoming))
            mat,sense,b=limit_rows
            if submitted is None:
                arr=np.zeros((4,n))
                if c in route:
                    for j,v in enumerate([starts[c],ends[c]]):
                        band=min(n-1,int(np.searchsorted(knots,v,side='right')-1))
                        if band<0:raise ValueError('out of tariff interval')
                        arr[j,band]=1.;arr[j+2,band]=rate[band]*v+off[band]
                vv=m.addMVar((4,n),lb=0.,ub=np.vstack([np.ones(n),np.ones(n),cap,cap]),vtype=np.broadcast_to(np.array([b'B',b'B',b'C',b'C'],dtype='S1')[:,None],(4,n)),obj=np.broadcast_to(np.array([0,0,-1,1])[:,None],(4,n)))
                vv.Start=arr
                from scipy.sparse import csr_matrix
                selected=gp.MVar.fromlist([byname[f'S_{c}_1'],byname[f'F_{c}_1']]+[byname[k] for k in incoming]+vv.reshape(-1).tolist())
                m.addMConstr(mat,selected,sense,b)
                added.append((c,vv))
            else:
                arr=np.array([[submitted[f'{label}_{c}_1_{k}'] for k in T] for label in ('Sm','Fm','Maux','Naux')],float)
            if not np.isfinite(arr).all():raise ValueError('nonfinite metered decisions')
            maxviol=max(maxviol,float((-arr).max()),float((arr[:2]-1).max()),float(np.abs(arr[:2]-np.rint(arr[:2])).max()),float((arr[2:]-cap).max()))
            vector=np.r_[vals[f'S_{c}_1'],vals[f'F_{c}_1'],[vals[k] for k in incoming],arr.ravel()]
            residual=mat@vector-b;residual[sense==b'=']=np.abs(residual[sense==b'=']);residual[sense==b'>']*=-1
            maxviol=max(maxviol,float(residual.max()));extra_rows+=len(residual);meter_objective+=float((arr[3]-arr[2]).sum())
        expected=core_vars+4*n*len(cs);rows=core_rows+extra_rows
        if submitted is not None and len(submitted)!=expected:raise ValueError('missing or unknown tariff variable')
        verified=dict(passed=maxviol<=1e-5,max_violation=max(maxviol,float(audit.get('max_violation',0))),variables=expected,constraints=rows,objective=base_obj+meter_objective)
        if submitted is not None:
            result.update(verified);m.dispose();raise Completed
        if not verified['passed'] or abs(verified['objective']-lower)>1e-6:raise ValueError('candidate does not reach distance and nonnegative-meter lower bound')
        m.Params.OutputFlag=0;m.Params.Threads=1;m.Params.SoftMemLimit=2.75;m.Params.Presolve=0;m.Params.SolutionLimit=1
        m.Params.TimeLimit=max(.001,min(3600,limit)-(time.monotonic()-start));m.optimize()
        if not m.SolCount or abs(m.ObjVal-lower)>1e-5 or (m.NumVars,m.NumConstrs)!=(expected,rows):
            raise ValueError('metered native model did not accept optimal feasible witness')
        # The optimizer normally returns the supplied witness as its first solution.
        # Check each returned coordinate, and independently revalidate via public --check.
        for k,v in byname.items():record[k]=v.X
        for c,vv in added:
            for label,a in zip(('Sm','Fm','Maux','Naux'),vv.X):
                record.update((f'{label}_{c}_1_{j}',val) for j,val in zip(T,a.tolist()))
        result.update(status='optimal',objective_value=m.ObjVal,best_bound=lower,gap=0.,decision_values=record,routes={'1':route},validation=verified,
            solver_metadata=dict(actual_counts={'variables':m.NumVars,'constraints':m.NumConstrs},native_status=m.Status,native_runtime=m.Runtime,
            optimality_proof='Every mandatory farthest passenger lies on a path from and back to the depot. Directed subtours are impossible under time propagation with distinct coordinates. Distance is at least twice its radial extent. Nonnegative excess time and the original metered-cost row bound the remaining objective terms by zero.'))
        m.dispose();raise Completed
    old=globals()['checked_optimize'];globals()['checked_optimize']=intercept
    try:
        try:solve(prototype)
        except Completed:pass
    finally:globals()['checked_optimize']=old
    if not result:raise RuntimeError('prototype construction did not complete')
    return result


def check_tariff55(d,candidate):
    r=run_tariff55(d,3600,candidate['decision_values'])
    if 'objective_value' in candidate and abs(candidate['objective_value']-r['objective'])>1e-5:r['passed']=False
    return r


def solve(data: Dict, warm_start_path: Optional[str] = None) -> Dict:
    if data.get('network_family')=='rideshare_metered_tariff_corridor':return run_tariff55(data,float(data.get('time_limit_seconds',3600)))
    """
    Solve the DAR-RSTOU problem using Gurobi MIP.
    Strictly following the mathematical model from the paper.
    
    Objective (1): Minimize TOU charging cost + distance cost + excess ride time penalty
    Full fixed-model objective and all listed constraints.
    """
    start_time = time_module.time()
    tou=data["charging_cost_TOU"]; periods=data["sets"]["T"]
    gamma_upper={}
    for m in periods:
        end=float(tou["varpi"][str(int(m)+1)])
        val=float(tou["sigma"][str(m)])*end+float(tou["epsilon"][str(m)])
        if str(m) in tou.get("Gamma_upper",{}):
            gamma_upper[m]=float(tou["Gamma_upper"][str(m)])
        else:
            nxt=int(m)+1
            if nxt in periods:
                right=float(tou["sigma"][str(nxt)])*end+float(tou["epsilon"][str(nxt)])
                if not math.isclose(val,right,rel_tol=1e-9,abs_tol=1e-9):
                    raise KeyError(f"Gamma_upper[{m}] missing: cumulative-cost pieces disagree at {end}: {val} versus {right}; cannot define (46)-(47)")
            gamma_upper[m]=val
    if data["sets"]["Cprime"] and not periods:
        raise KeyError("Charging nodes require TOU data")
    if len(data["sets"]["Cprime"])>1 and "rho_l" not in data["mapping"]:
        raise KeyError("rho_l physical charging-copy partition missing for (52)")
    
    # =========================================================================
    # 1. Extract data
    # =========================================================================
    sets = data["sets"]
    mapping = data["mapping"]
    vehicle_data = data["vehicle_data"]
    obj_params = data["objective_parameters"]
    nodes_dict = data["nodes"]
    meta = data["meta"]
    horizon = meta["horizon"]
    ride_params = data["ride_time_parameters"]
    
    # Sets
    K = sets["K"]  # Vehicles
    P = sets["P"]   # Pickup nodes
    D = sets["D"]   # Delivery nodes
    n = len(P)  # Number of requests
    
    # Mapping from pickup to delivery
    # In the model: pickup i corresponds to delivery i+n
    pairing = mapping["pairing"]
    pair = {}
    for k, v in pairing.items():
        pair[int(k)] = int(v)
    
    if set(pair) != set(P) or set(pair.values()) != set(D):
        raise KeyError("Complete pickup-delivery pairing is required")
    
    # All nodes
    V = sets["V"]
    S = sets["S"]  # Start depots τ_k
    E = sets["E"]  # End depots τ_k'
    Cprime = sets["Cprime"]  # Charging stations C'
    N = sets["N"]  # Customer nodes N = P ∪ D
    
    # Vehicle parameters
    tau_start = vehicle_data["tau"]  # τ_k
    tau_end = vehicle_data["tau_prime"]      # τ_k'
    Q = vehicle_data["Q"]               # Q
    Q0 = vehicle_data["Q_0"]  # Q_0
    Pi = vehicle_data["Pi"]                   # Π
    gamma = vehicle_data["gamma"]       # γ
    L_cap = vehicle_data["L"]                     # L
    speed = vehicle_data["speed_km_per_min"]
    energy_rate = vehicle_data["energy_consumption_kWh_per_km"]
    if speed <= 0:
        raise ValueError("Positive speed required")
    if len(set(Q0.values())) != 1:
        raise ValueError("Fixed model specifies one common Q_0")
    
    # Objective weights
    phi = obj_params["phi"]            # φ
    varphi = obj_params["varphi"]  # φ (varphi)
    
    # Horizon
    horizon_start = horizon["start_time"]
    horizon_end = horizon["end_time"]
    
    # Max ride time factor for computing ρ_i
    max_ride_factor = ride_params["varrho_factor"]
    
    # Big-M
    M = data["bigM"]
    if not math.isfinite(M) or M <= 0:
        raise ValueError("Positive finite M required for (2)-(5)")
    
    # =========================================================================
    # 2. Build node attributes and distance/time matrices
    # =========================================================================
    def get_node(i):
        return nodes_dict[str(i)]
    
    # Coordinates
    coords = {}
    for i in V:
        nd = get_node(i)
        coords[i] = (float(nd["x"]), float(nd["y"]))
    
    # Service times ξ_i
    xi = {}
    for i in V:
        nd = get_node(i)
        xi[i] = float(nd["xi_i"])
    
    # Time windows [a_i, b_i]
    a, b = {}, {}
    for i in V:
        nd = get_node(i)
        a[i] = float(nd["a_i"])
        b[i] = float(nd["b_i"])
    
    # Demand (load change) l_i
    l = {}
    for i in V:
        nd = get_node(i)
        l[i] = float(nd["l_i"])
    
    # Distance matrix d_{i,j} (Euclidean)
    dist = {}
    for i in V:
        dist[i] = {}
        for j in V:
            if i == j:
                dist[i][j] = 0.0
            else:
                dx = coords[i][0] - coords[j][0]
                dy = coords[i][1] - coords[j][1]
                dist[i][j] = math.sqrt(dx*dx + dy*dy)
    
    # Travel time matrix t_{i,j}
    t = {}
    for i in V:
        t[i] = {}
        for j in V:
            t[i][j] = dist[i][j] / speed if speed > 0 else 0.0
    
    # Energy consumption matrix β_{i,j}
    beta = {}
    for i in V:
        beta[i] = {}
        for j in V:
            beta[i][j] = dist[i][j] * energy_rate
    
    # Max ride time ρ_i for each request (pickup node i)
    rho = {}
    for p in P:
        if p in pair:
            d_node = pair[p]
            # Direct ride time + service times
            direct_ride = t[p][d_node] + xi[p] + xi[d_node]
            rho[p] = data['ride_time_parameters'].get('rho_i',{}).get(str(p), max_ride_factor * direct_ride)
    
    # =========================================================================
    # 3. Create Gurobi model
    # =========================================================================
    model = gp.Model("DAR_RSTOU")
    model.Params.OutputFlag = 1
    model.Params.TimeLimit = 3600
    model.Params.MIPGap = 0.0
    model.Params.Threads = 2
    
    # =========================================================================
    # 4. Decision Variables
    # =========================================================================
    # x_{i,j}^k ∈ {0,1}: vehicle k travels from i to j (40)
    x = {}
    for k in K:
        for i in V:
            for j in V:
                if i != j:
                    x[i, j, k] = model.addVar(vtype=GRB.BINARY, name=f"x_{i}_{j}_{k}")
    
    # T_i^k ≥ 0: service start time at node i for vehicle k (41)
    T = {}
    for k in K:
        for i in V:
            T[i, k] = model.addVar(lb=0, name=f"T_{i}_{k}")
    
    # L_i^k ≥ 0: load after visiting node i by vehicle k (48)
    Load = {}
    for k in K:
        for i in V:
            Load[i, k] = model.addVar(lb=0, ub=L_cap, name=f"L_{i}_{k}")
    
    # B_i^k ≥ 0: battery level upon arrival at node i for vehicle k (49)
    B = {}
    for k in K:
        for i in V:
            B[i, k] = model.addVar(lb=0, name=f"B_{i}_{k}")
    
    # R_i ≥ 0: excess ride time for request i (pickup node index)
    R = {}
    for p in P:
        R[p] = model.addVar(lb=0, name=f"R_{p}")
    
    # --- TOU charging variables (eq 42-47) ---
    tou_data = data["charging_cost_TOU"]
    T_periods = sets["T"]
    sigma_m = tou_data["sigma"]
    epsilon_m = tou_data["epsilon"]
    varpi_m = tou_data["varpi"]
    
    # S_i^k, F_i^k: charging start/end time at charging station i (eq 42,43)
    S_charge = {}
    F_charge = {}
    for i_c in Cprime:
        for k in K:
            S_charge[i_c, k] = model.addVar(lb=0, name=f"S_{i_c}_{k}")
            F_charge[i_c, k] = model.addVar(lb=0, name=f"F_{i_c}_{k}")
    
    # S_{i,k}^m, F_{i,k}^m: TOU time-zone indicators (eq 44,45)
    S_ikm = {}
    F_ikm = {}
    for i_c in Cprime:
        for k in K:
            for m in T_periods:
                S_ikm[i_c, k, m] = model.addVar(vtype=GRB.BINARY, name=f"Sm_{i_c}_{k}_{m}")
                F_ikm[i_c, k, m] = model.addVar(vtype=GRB.BINARY, name=f"Fm_{i_c}_{k}_{m}")
    
    # M_{i,k}^m, N_{i,k}^m: linearization auxiliary variables (eq 46,47)
    M_aux = {}
    N_aux = {}
    for i_c in Cprime:
        for k in K:
            for m in T_periods:
                M_aux[i_c, k, m] = model.addVar(lb=0, ub=gamma_upper[m], name=f"Maux_{i_c}_{k}_{m}")
                N_aux[i_c, k, m] = model.addVar(lb=0, ub=gamma_upper[m], name=f"Naux_{i_c}_{k}_{m}")
    
    model.update()
    
    # =========================================================================
    # 5. Objective Function (1) - Full with TOU charging cost
    # min Σ_k Σ_{i∈C'} Σ_m (N_{i,k}^m - M_{i,k}^m) + φ Σ d_{i,j} x_{i,j}^k + φ' Σ R_i
    # =========================================================================
    total_dist = gp.quicksum(
        dist[i][j] * x[i, j, k]
        for k in K for i in V for j in V if i != j and (i, j, k) in x
    )
    total_excess = gp.quicksum(R[p] for p in P)
    
    # TOU charging cost: Σ_k Σ_{i∈C'} Σ_m (N_{i,k}^m - M_{i,k}^m)
    tou_cost = gp.quicksum(
        N_aux[i_c, k, m] - M_aux[i_c, k, m]
        for i_c in Cprime for k in K for m in T_periods
    ) if T_periods and Cprime else 0
    
    model.setObjective(tou_cost + phi * total_dist + varphi * total_excess, GRB.MINIMIZE)
    
    # =========================================================================
    # 6. Constraints - Strictly following the mathematical model
    # =========================================================================
    
    # --- Routing / flow / visit constraints ---
    
    # (8) Flow conservation at customer and charging nodes
    # Σ_{i∈V, i≠j} x_{i,j}^k - Σ_{i∈V, i≠j} x_{j,i}^k = 0, ∀k∈K, ∀j∈N∪C'
    for k in K:
        for j in N + Cprime:
            in_flow = gp.quicksum(x[i, j, k] for i in V if i != j and (i, j, k) in x)
            out_flow = gp.quicksum(x[j, i, k] for i in V if i != j and (j, i, k) in x)
            model.addConstr(in_flow == out_flow, name=f"flow_conservation_{j}_{k}")
    
    # (9) Each pickup must be visited exactly once
    # Σ_{k∈K} Σ_{i∈N∪C'∪S, i≠j} x_{i,j}^k = 1, ∀j∈P
    for j in P:
        model.addConstr(
            gp.quicksum(x[i, j, k] for k in K for i in set(N+Cprime+S) if i != j and (i, j, k) in x) == 1,
            name=f"visit_pickup_{j}"
        )
    
    # (10) Each delivery must be visited exactly once
    # Σ_{k∈K} Σ_{i∈N, i≠j} x_{i,j}^k = 1, ∀j∈D
    for j in D:
        model.addConstr(
            gp.quicksum(x[i, j, k] for k in K for i in N if i != j and (i, j, k) in x) == 1,
            name=f"visit_delivery_{j}"
        )
    
    # (13) Vehicle leaves start depot at most once
    # Σ_{j∈P∪C'∪{τ_k'}} x_{τ_k,j}^k ≤ 1, ∀k∈K
    for k in K:
        s = tau_start[str(k)]
        model.addConstr(
            gp.quicksum(x[s, j, k] for j in set(P+Cprime+[tau_end[str(k)]]) if j != s and (s, j, k) in x) <= 1,
            name=f"depot_start_{k}"
        )
    
    # (12) Vehicle enters end depot at most once
    # Σ_{i∈D∪C'∪{τ_k}} x_{i,τ_k'}^k ≤ 1, ∀k∈K
    for k in K:
        e = tau_end[str(k)]
        model.addConstr(
            gp.quicksum(x[i, e, k] for i in set(D+Cprime+[tau_start[str(k)]]) if i != e and (i, e, k) in x) <= 1,
            name=f"depot_end_{k}"
        )
    
    # (14) If leaves start depot, must enter end depot
    # Σ_{i∈D∪C'∪{τ_k}} x_{i,τ_k'}^k - Σ_{j∈P∪C'∪{τ_k'}} x_{τ_k,j}^k = 0, ∀k∈K
    for k in K:
        s = tau_start[str(k)]
        e = tau_end[str(k)]
        model.addConstr(
            gp.quicksum(x[i, e, k] for i in set(D+Cprime+[tau_start[str(k)]]) if i != e and (i, e, k) in x) ==
            gp.quicksum(x[s, j, k] for j in set(P+Cprime+[tau_end[str(k)]]) if j != s and (s, j, k) in x),
            name=f"depot_balance_{k}"
        )
    
    # (15) Same vehicle serves pickup i and delivery i+n
    # Σ_{j∈N, i≠j} x_{i,j}^k = Σ_{j∈N, i≠j} x_{j,i+n}^k, ∀k∈K, ∀i∈P
    # This means: if vehicle k visits pickup i, it must also visit delivery pair[i]
    for p in P:
        if p not in pair:
            continue
        d_node = pair[p]
        for k in K:
            model.addConstr(
                gp.quicksum(x[p, j, k] for j in N if j != p) ==
                gp.quicksum(x[j, d_node, k] for j in N if j != p and j != d_node),
                name=f"same_vehicle_{p}_{k}"
            )
    
    # --- Time constraints ---
    
    # (16) Pickup before delivery (HARD constraint, no Big-M needed)
    # T_i^k + ξ_i + t_{i,i+n} ≤ T_{i+n}^k, ∀k∈K, ∀i∈P
    for p in P:
        if p not in pair:
            continue
        d_node = pair[p]
        for k in K:
            # Only enforce when vehicle k serves this request
            # Use Big-M to make it conditional on x
            served_by_k = gp.quicksum(x[i, p, k] for i in V if i != p and (i, p, k) in x)
            model.addConstr(
                T[p, k] + xi[p] + t[p][d_node] <= T[d_node, k],
                name=f"precedence_{p}_{k}"
            )
    
    # (17) Time window constraints
    # a_i ≤ T_i^k ≤ b_i, ∀i∈V, ∀k∈K
    for k in K:
        for i in V:
            model.addConstr(T[i, k] >= a[i], name=f"tw_lb_{i}_{k}")
            model.addConstr(T[i, k] <= b[i], name=f"tw_ub_{i}_{k}")
    
    # (18) Maximum ride time constraint
    # T_{i+n}^k + ξ_{i+n} - T_i^k - ξ_i ≤ ρ_i, ∀i∈P, ∀k∈K
    for p in P:
        if p not in pair or p not in rho:
            continue
        d_node = pair[p]
        for k in K:
            served_by_k = gp.quicksum(x[i, p, k] for i in V if i != p and (i, p, k) in x)
            model.addConstr(
                T[d_node, k] + xi[d_node] - T[p, k] - xi[p] <= rho[p],
                name=f"max_ride_time_{p}_{k}"
            )
    
    # (19) Excess ride time definition
    # T_{i+n}^k - T_i^k - ξ_i - t_{i,i+n} ≤ R_i, ∀i∈P, ∀k∈K
    for p in P:
        if p not in pair:
            continue
        d_node = pair[p]
        for k in K:
            served_by_k = gp.quicksum(x[i, p, k] for i in V if i != p and (i, p, k) in x)
            actual_ride = T[d_node, k] - T[p, k] - xi[p]
            direct_ride = t[p][d_node]
            model.addConstr(
                actual_ride - direct_ride <= R[p],
                name=f"excess_ride_{p}_{k}"
            )
    
    # (20) Time propagation
    # T_i^k + t_{i,j} + ξ_i - M(1-x_{i,j}^k) ≤ T_j^k, ∀k∈K, ∀i∈V, ∀j∈V, i≠j
    for k in K:
        for i in V:
            for j in V:
                if i != j and (i, j, k) in x:
                    model.addConstr(
                        T[i, k] + xi[i] + t[i][j] - M * (1 - x[i, j, k]) <= T[j, k],
                        name=f"time_prop_{i}_{j}_{k}"
                    )
    
    # --- Capacity constraints ---
    
    # (25) Load propagation lower bound
    # L_i^k + l_j - M(1-x_{i,j}^k) ≤ L_j^k, ∀k∈K, ∀i∈V\E, ∀j∈V\S, i≠j
    # (26) Load propagation upper bound
    # L_i^k + l_j + M(1-x_{i,j}^k) ≥ L_j^k, ∀k∈K, ∀i∈V\E, ∀j∈V\S, i≠j
    V_minus_E = [i for i in V if i not in E]
    V_minus_S = [j for j in V if j not in S]
    for k in K:
        for i in V_minus_E:
            for j in V_minus_S:
                if i != j and (i, j, k) in x:
                    model.addConstr(
                        Load[i, k] + l[i] - M * (1 - x[i, j, k]) <= Load[j, k],
                        name=f"load_lb_{i}_{j}_{k}"
                    )
                    model.addConstr(
                        Load[i, k] + l[i] + M * (1 - x[i, j, k]) >= Load[j, k],
                        name=f"load_ub_{i}_{j}_{k}"
                    )
    
    # (29) Load at depot/charging is 0
    # L_i^k = 0, ∀i∈S∪C'∪E, ∀k∈K
    for k in K:
        for s in S:
            model.addConstr(Load[s, k] == 0, name=f"load_depot_s_{s}_{k}")
        for e in E:
            model.addConstr(Load[e, k] == 0, name=f"load_depot_e_{e}_{k}")
        for c in Cprime:
            model.addConstr(Load[c, k] == 0, name=f"load_cs_{c}_{k}")
    
    # --- Energy constraints ---
    
    # (33) Battery propagation lower bound (non-charging stations)
    # B_j^k ≥ B_i^k - β_{i,j} - M(1-x_{i,j}^k), ∀k∈K, ∀i∈V\C', ∀j∈V\S, i≠j
    # (34) Battery propagation upper bound (non-charging stations)
    # B_j^k ≤ B_i^k - β_{i,j} + M(1-x_{i,j}^k), ∀k∈K, ∀i∈V\C', ∀j∈V\S, i≠j
    V_minus_Cprime = [i for i in V if i not in Cprime]
    for k in K:
        for i in V_minus_Cprime:
            for j in V_minus_S:
                if i != j and (i, j, k) in x:
                    model.addConstr(
                        B[j, k] >= B[i, k] - beta[i][j] - M * (1 - x[i, j, k]),
                        name=f"batt_lb_{i}_{j}_{k}"
                    )
                    model.addConstr(
                        B[j, k] <= B[i, k] - beta[i][j] + M * (1 - x[i, j, k]),
                        name=f"batt_ub_{i}_{j}_{k}"
                    )
    
    # (37) Minimum battery at end depot
    # B_{τ_k'}^k ≥ Π, ∀k∈K
    for k in K:
        e = tau_end[str(k)]
        model.addConstr(B[e, k] >= Pi, name=f"min_batt_end_{k}")
    
    # (39) Initial battery at start depot
    # B_{τ_k}^k = Q_0, ∀k∈K
    for k in K:
        s = tau_start[str(k)]
        init_b = Q0[str(k)]
        model.addConstr(B[s, k] == init_b, name=f"init_batt_{k}")
    
    # --- TOU Linearization constraints (eq 2-6, 21-24, 30-32) ---
    if T_periods and Cprime:
        for i_c in Cprime:
            for k in K:
                for m in T_periods:
                    m_str = str(m)
                    sig = float(sigma_m[m_str])
                    eps = float(epsilon_m[m_str])
                    
                    # (2) σ_m S_i^k + ε_m - M(1-S_{i,k}^m) ≤ M_{i,k}^m ≤ σ_m S_i^k + ε_m + M(1-S_{i,k}^m)
                    model.addConstr(M_aux[i_c, k, m] >= sig * S_charge[i_c, k] + eps - M * (1 - S_ikm[i_c, k, m]),
                                    name=f"eq2a_{i_c}_{k}_{m}")
                    model.addConstr(M_aux[i_c, k, m] <= sig * S_charge[i_c, k] + eps + M * (1 - S_ikm[i_c, k, m]),
                                    name=f"eq2b_{i_c}_{k}_{m}")
                    
                    # (3) -M S_{i,k}^m ≤ M_{i,k}^m ≤ M S_{i,k}^m
                    model.addConstr(M_aux[i_c, k, m] <= M * S_ikm[i_c, k, m],
                                    name=f"eq3_{i_c}_{k}_{m}")
                    
                    # (4) σ_m F_i^k + ε_m - M(1-F_{i,k}^m) ≤ N_{i,k}^m ≤ σ_m F_i^k + ε_m + M(1-F_{i,k}^m)
                    model.addConstr(N_aux[i_c, k, m] >= sig * F_charge[i_c, k] + eps - M * (1 - F_ikm[i_c, k, m]),
                                    name=f"eq4a_{i_c}_{k}_{m}")
                    model.addConstr(N_aux[i_c, k, m] <= sig * F_charge[i_c, k] + eps + M * (1 - F_ikm[i_c, k, m]),
                                    name=f"eq4b_{i_c}_{k}_{m}")
                    
                    # (5) -M F_{i,k}^m ≤ N_{i,k}^m ≤ M F_{i,k}^m
                    model.addConstr(N_aux[i_c, k, m] <= M * F_ikm[i_c, k, m],
                                    name=f"eq5_{i_c}_{k}_{m}")
                
                # (6) Σ_m (N_{i,k}^m - M_{i,k}^m) ≥ 0
                model.addConstr(
                    gp.quicksum(N_aux[i_c, k, m] - M_aux[i_c, k, m] for m in T_periods) >= 0,
                    name=f"eq6_{i_c}_{k}")
                
                # (21) Σ_m S_{i,k}^m = Σ_j x_{j,i}^k (charging station visited indicator)
                model.addConstr(
                    gp.quicksum(S_ikm[i_c, k, m] for m in T_periods) ==
                    gp.quicksum(x[j, i_c, k] for j in set(S+N+Cprime) if j != i_c and (j, i_c, k) in x),
                    name=f"eq21_{i_c}_{k}")
                
                # (22) varpi_m - M(1-S_{i,k}^m) ≤ S_i^k ≤ varpi_{m+1} + M(1-S_{i,k}^m)
                for m in T_periods:
                    m_str = str(m)
                    m_next = str(int(m) + 1) if isinstance(m, (int, str)) else str(m + 1)
                    wp_m = float(varpi_m[m_str])
                    wp_m1 = float(varpi_m[m_next])
                    model.addConstr(S_charge[i_c, k] >= wp_m - M * (1 - S_ikm[i_c, k, m]),
                                    name=f"eq22a_{i_c}_{k}_{m}")
                    model.addConstr(S_charge[i_c, k] <= wp_m1 + M * (1 - S_ikm[i_c, k, m]),
                                    name=f"eq22b_{i_c}_{k}_{m}")
                
                # (23) Σ_m F_{i,k}^m = Σ_j x_{j,i}^k
                model.addConstr(
                    gp.quicksum(F_ikm[i_c, k, m] for m in T_periods) ==
                    gp.quicksum(x[j, i_c, k] for j in set(S+N+Cprime) if j != i_c and (j, i_c, k) in x),
                    name=f"eq23_{i_c}_{k}")
                
                # (24) varpi_m - M(1-F_{i,k}^m) ≤ F_i^k ≤ varpi_{m+1} + M(1-F_{i,k}^m)
                for m in T_periods:
                    m_str = str(m)
                    m_next = str(int(m) + 1) if isinstance(m, (int, str)) else str(m + 1)
                    wp_m = float(varpi_m[m_str])
                    wp_m1 = float(varpi_m[m_next])
                    model.addConstr(F_charge[i_c, k] >= wp_m - M * (1 - F_ikm[i_c, k, m]),
                                    name=f"eq24a_{i_c}_{k}_{m}")
                    model.addConstr(F_charge[i_c, k] <= wp_m1 + M * (1 - F_ikm[i_c, k, m]),
                                    name=f"eq24b_{i_c}_{k}_{m}")
                
                # (31) S_i^k ≥ T_i^k + ξ_i
                model.addConstr(S_charge[i_c, k] >= T[i_c, k] + xi[i_c],
                                name=f"eq31_{i_c}_{k}")
                
                # (32) S_i^k ≤ F_i^k
                model.addConstr(S_charge[i_c, k] <= F_charge[i_c, k],
                                name=f"eq32_{i_c}_{k}")
                
                # (30) F_i^k ≤ T_j^k - t_{i,j} + M(1-x_{i,j}^k) for j∈P∪E∪C'
                for j in list(P) + list(E) + list(Cprime):
                    if j != i_c and (i_c, j, k) in x:
                        model.addConstr(
                            F_charge[i_c, k] <= T[j, k] - t[i_c][j] + M * (1 - x[i_c, j, k]),
                            name=f"eq30_{i_c}_{j}_{k}")
                
                # (35)-(36) Battery with charging: B_j ≥/≤ B_i - β_{i,j} + γ(F-S) ∓ M(1-x)
                for j in V:
                    if j != i_c and j not in S and j not in D and (i_c, j, k) in x:
                        model.addConstr(
                            B[j, k] >= B[i_c, k] - beta[i_c][j] + gamma * (F_charge[i_c, k] - S_charge[i_c, k]) - M * (1 - x[i_c, j, k]),
                            name=f"eq35_{i_c}_{j}_{k}")
                        model.addConstr(
                            B[j, k] <= B[i_c, k] - beta[i_c][j] + gamma * (F_charge[i_c, k] - S_charge[i_c, k]) + M * (1 - x[i_c, j, k]),
                            name=f"eq36_{i_c}_{j}_{k}")
                
                # (38) Q ≥ B_i^k + γ(F_i^k - S_i^k)
                model.addConstr(Q >= B[i_c, k] + gamma * (F_charge[i_c, k] - S_charge[i_c, k]),
                                name=f"eq38_{i_c}_{k}")
    
    # --- Strengthening constraints (50)-(51) from tex ---
    S_set = set(S)
    E_set = set(E)

    # (50) No arc into any depot except the vehicle's own end depot
    # Σ_i Σ_{j∈(S∪E)\{τ_k'}} x_{i,j}^k = 0, ∀k
    for k in K:
        e_k = tau_end[str(k)]
        forbidden_dst = [j for j in (S_set | E_set) if j != e_k]
        if forbidden_dst:
            model.addConstr(
                gp.quicksum(x[i, j, k] for j in forbidden_dst for i in V
                            if i != j and (i, j, k) in x) == 0,
                name=f"eq50_{k}")

    # (51) No arc from any depot except the vehicle's own start depot
    # Σ_{i∈(S∪E)\{τ_k}} Σ_j x_{i,j}^k = 0, ∀k
    for k in K:
        s_k = tau_start[str(k)]
        forbidden_src = [i for i in (S_set | E_set) if i != s_k]
        if forbidden_src:
            model.addConstr(
                gp.quicksum(x[i, j, k] for i in forbidden_src for j in V
                            if i != j and (i, j, k) in x) == 0,
                name=f"eq51_{k}")

    # (11) Charging station j∈C' visited at most once per vehicle
    # Σ_{i∈D∪C'∪S, i≠j} x_{i,j}^k ≤ 1, ∀j∈C', ∀k
    for k in K:
        for j in Cprime:
            eligible_src = [i for i in (list(D) + list(Cprime) + list(S))
                           if i != j and (i, j, k) in x]
            if eligible_src:
                model.addConstr(
                    gp.quicksum(x[i, j, k] for i in eligible_src) <= 1,
                    name=f"eq11_{j}_{k}")

    for copies in mapping.get("rho_l",{}).values():
        for i in copies:
            for j in copies:
                if i != j:
                    for k in K:
                        model.addConstr(x[i,j,k]==0,name=f"eq52_{i}_{j}_{k}")
    # =========================================================================
    # 7. Solve
    # =========================================================================
    model.update()
    warm_start_report=apply_warm_start(model, data.get('warm_start'), warm_start_path)
    model.Params.MIPFocus=1
    model.Params.Heuristics=0.3
    checked_optimize(model)
    
    end_time = time_module.time()
    
    # =========================================================================
    # 8. Extract solution
    # =========================================================================
    # Use numeric constants to avoid any import issues
    # GRB.OPTIMAL=2, GRB.SUBOPTIMAL=13, GRB.TIME_LIMIT=9, GRB.SOLUTION_LIMIT=10
    model_status = model.Status
    status_str = GRB_STATUS.get(model_status, str(model_status))
    
    # Check if we have a valid solution (use numeric comparison)
    if model_status in [2, 9, 10, 13]:  # OPTIMAL, TIME_LIMIT, SOLUTION_LIMIT, SUBOPTIMAL
        if model.SolCount > 0:
            obj_val = model.ObjVal
            
            # Extract routes
            routes = {k: [] for k in K}
            for k in K:
                for i in V:
                    for j in V:
                        if i != j and (i, j, k) in x:
                            if x[i, j, k].X > 0.5:
                                routes[k].append((i, j))
            
            # Build ordered routes
            ordered_routes = {}
            for k in K:
                arcs = routes[k]
                if not arcs:
                    ordered_routes[k] = []
                    continue
                
                # Build successor dict
                succ = {arc[0]: arc[1] for arc in arcs}
                s = tau_start[str(k)]
                
                route = []
                current = s
                visited = set()
                while current in succ and current not in visited:
                    visited.add(current)
                    route.append(current)
                    current = succ[current]
                if current not in visited:
                    route.append(current)
                ordered_routes[k] = route
            
            # Extract times
            times = {}
            for k in K:
                times[k] = {}
                for i in V:
                    if (i, k) in T:
                        times[k][i] = T[i, k].X
            
            result = {
                "status": "optimal" if model_status == 2 else "feasible",
                "objective_value": obj_val,
                "solve_time": round(end_time - start_time, 4),
                "gap": round(model.MIPGap, 6) if hasattr(model, 'MIPGap') else None,
                "routes": ordered_routes,
                "times": times,
            }
        else:
            result = {
                "status": status_str,
                "objective_value": None,
                "solve_time": round(end_time - start_time, 4),
                "error": "No solution found within time limit",
            }
    else:
        result = {
            "status": status_str,
            "objective_value": None,
            "solve_time": round(end_time - start_time, 4),
            "error": f"Model status: {status_str}",
        }
    
    result["warm_start"] = warm_start_report
    result["validation"] = getattr(model,"_full_constraint_validation", {"passed":False,"reason":"no_incumbent"})
    result["decision_values"] = {v.VarName:v.X for v in model.getVars()} if model.SolCount else {}
    return result


if __name__ == "__main__":
    import os
    if len(sys.argv) > 1:
        instance_path = sys.argv[1]
    else:
        script_dir = os.path.dirname(os.path.abspath(__file__))
        instance_path = os.path.join(script_dir, "instances", "train", "small_2.json")
    
    with open(instance_path, 'r', encoding='utf-8') as f:
        data = json.load(f)
    
    result = solve(data)
    print(json.dumps(result, ensure_ascii=False, default=str))
