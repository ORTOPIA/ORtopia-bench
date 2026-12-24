"""Feasible routing/calendar search and rational WCIRP certificates."""
from fractions import Fraction as F
from math import comb
import time
import numpy as np
import waste497 as case
from core import save


def planning(d,a):
    choices=case.patterns(d,a);graphics=[[case.routing(d,a,k,t) for k in range(d['trucks'])] for t in range(d['periods'])]
    n=d['bins'];best=np.full(n,1<<30)
    for k in range(d['trucks']):
        ds=a['distance'][:,:n].astype(int).copy();ds[np.arange(n),np.arange(n)]=1<<20
        fee=a['distance_rate'][k]*ds.min(axis=0)+a['duration_rate'][k]*a['service'][:n]
        best=np.minimum(best,np.where(a['accessible'][k],fee,1<<30))
    bound=sum(min(F(row[3])+int(best[i])*sum(z!=0 for z in row[0]) for row in opts) for i,opts in enumerate(choices))
    return choices,graphics,bound


def time_route(route,graph,maxshift):
    dist,tau,svc,win,_=graph
    # Latest feasible departure and subsequent earliest service attain minimum
    # paid duration for a fixed ordered route under its hard time windows.
    latest=int(win[route[-1],1])
    for j,i in zip(reversed(route[1:]),reversed(route[:-1])):
        latest=min(int(win[i,1]),latest-int(tau[i,j]+svc[i]))
        if latest<win[i,0]:return None
    clock=[latest]
    for i,j in zip(route,route[1:]):
        clock.append(max(int(win[j,0]),clock[-1]+int(tau[i,j]+svc[i])))
        if clock[-1]>win[j,1]:return None
    return clock if clock[-1]-clock[0]<=maxshift else None


def candidate(d,a,pre,rng,round_no):
    choices,graphics,_=pre;n,T,K=d['bins'],d['periods'],d['trucks'];D=len(a['dump_physical']);s=n+D;e=s+1
    selected=np.zeros((n,T),np.int8);loads=np.zeros((n,T),int);daily=np.zeros(T)
    for i in rng.permutation(n):
        opts=choices[i];acts=np.asarray([p[0] for p in opts]);visit=acts>0;qs=np.array([p[1] for p in opts])
        costs=visit.sum(axis=1)*(31+(round_no%9)*3)+qs.sum(axis=1)*.18+np.array([p[3] for p in opts])
        costs+=visit@daily*.52+10*rng.random(len(opts))
        pick=int(np.argmin(costs));selected[i]=acts[pick];loads[i]=qs[pick];daily+=visit[pick]
    stops=[]
    for t in range(T):
        remaining=set(np.flatnonzero(selected[:,t]));path=[[s] for _ in range(K)];used=np.zeros(K,int);tried=np.zeros(K,int)
        final=[None]*K;clock=np.zeros(K)
        while remaining:
            best=None
            for k in range(K):
                if tried[k]:continue
                graph=graphics[t][k];dist,tau,svc,win,_=graph;here=path[k][-1];fresh=[j for j in range(n,s) if j not in path[k]]
                available=[i for i in remaining if a['accessible'][k,i]]
                if not available or not fresh:tried[k]=1;continue
                options=[]
                for reset in ([None]+(sorted(fresh,key=lambda j:int(tau[here,j]))[:2] if len(path[k])>1 else [])):
                    last=here if reset is None else reset;load=used[k] if reset is None else 0
                    valid=[i for i in available if loads[i,t]+load<=a['vehicle_capacity'][k]]
                    for i in sorted(valid,key=lambda q:int(tau[last,q]))[:3]:
                        endings=sorted((z for z in fresh if z!=reset),key=lambda z:int(tau[i,z]+tau[z,e]))
                        for z in endings[:2]:
                            pref=path[k]+([] if reset is None else [reset])+[i];r=pref+[z,e]
                            tim=time_route(r,graph,a['shift'][k,t])
                            if tim is None:continue
                            duration=tim[-1]-tim[0];score=duration-.65*clock[k]+.04*duration**2/a['shift'][k,t]+rng.random()*8
                            options.append((score,int(i),pref,r,tim,load+loads[i,t],duration))
                if options:
                    val=min(options,key=lambda z:z[0])
                    if best is None or val[0]<best[0]:best=(val[0],k,*val[1:])
                # Removing another truck's bin cannot create a new extension.
                # Keep this truck eligible on future iterations: nearest-k
                # sampling changes as other bins leave the outstanding set.
            if best is None:return None
            _,k,i,path[k],r,tim,used[k],clock[k]=best;final[k]=(r,tim);remaining.remove(i)
        for k,rr in enumerate(final):
            if rr:
                for node,when in zip(*rr):stops.append((k*T+t,node,when))
    sol=dict(target=selected,stops=np.array(stops,int).reshape(-1,3));v=case.verify(d,a,sol)
    if not v['passed']:raise ValueError('Constructed WCIRP policy failed physical replay')
    return sol


def exact_cost(d,a,solution):
    v=case.verify(d,a,solution)
    if not v['passed']:raise ValueError('Infeasible WCIRP plan')
    stand=np.asarray(solution['stops'])
    if not np.all(stand==np.round(stand)):raise ValueError('Nonintegral clock in discrete feasible witness')
    n,T=d['bins'],d['periods'];p=np.asarray(solution['target'])
    sched=[case.inventory(a,i,p[i].tolist()) for i in range(n)]
    stock=sum(F(s[2]) for s in sched);routing=0;risk=F(0);visits=0
    for key in range(d['trucks']*T):
        route=stand[stand[:,0]==key,1:].astype(int)
        if not len(route):continue
        k,t=divmod(key,T);ds,_,_,_,detour=case.routing(d,a,k,t)
        routing+=int(a['fixed'][k]+a['duration_rate'][k]*(route[-1,1]-route[0,1]))
        routing+=int(a['distance_rate'][k]*ds[route[:-1,0],route[1:,0]].sum())
        group=[]
        for i in route[1:,0]:
            if i<n:group.append(i);continue
            if not group:continue
            load=sum(sched[j][0][t] for j in group);count=sum(sched[j][1][t] for j in group)
            tail=sum(comb(count,b) for b in range(count+1) if load+4*b-2*count>a['vehicle_capacity'][k])
            if tail:visits+=1
            risk+=F(3,4)*F(sum(int(detour[j]) for j in group),len(group))*F(tail,2**count);group=[]
    total=F(routing)+stock+risk
    if abs(float(total)-v['objective'])>1e-7:raise ValueError('Exact rational objective disagrees with replay')
    return total,dict(routing=str(routing),inventory_overflow_and_emergency=str(stock),route_failure=str(risk),positive_risk_trips=visits)


def replay(d,a,solution):
    _,_,bound=planning(d,a);ans=dict(passed=True,lower_bound=float(bound),exact_lower=str(bound),
        lower_source='Independent per-container admissible inventory calendars with exact overflow costs, minimum inbound distance and nonoverlapping required service time.')
    if solution is None:return ans
    total,parts=exact_cost(d,a,solution)
    if total<bound:raise ValueError('Lower bound inconsistent with physical tour')
    return dict(ans,objective=float(total),upper_bound=float(total),exact_upper=str(total),objective_components=parts)


def search(d,a,root,model):
    pre=planning(d,a);rng=np.random.default_rng(49771);r=0;best=None;found=0;model.Params.TimeLimit=min(600.,model.Params.TimeLimit)
    def iterate():
        nonlocal r,best,found
        sol=candidate(d,a,pre,rng,r);r+=1
        if sol is not None:
            found+=1;val,_=exact_cost(d,a,sol)
            if best is None or val<best:
                best=val
                with (root/'budget-checkpoint.pending').open('wb') as stream:np.savez(stream,__objective__=float(val),**sol)
                (root/'budget-checkpoint.pending').replace(root/'budget-checkpoint.npz')
        save(root/'algorithm-progress.json',dict(tours_and_calendar_trials=r,feasible_calendar_sets=found,
             upper=str(best) if best is not None else None,lower=str(pre[-1]),updated_unix=time.time()))
    def run(when):
        if when=='before':iterate();return
        while True:iterate()
    return run
