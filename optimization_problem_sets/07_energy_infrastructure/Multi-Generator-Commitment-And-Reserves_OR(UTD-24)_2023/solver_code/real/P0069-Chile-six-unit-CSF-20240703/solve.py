from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json,time,hashlib
P=Path(__file__).resolve().parent
v=json.loads((P/'input.json').read_text());us=v['units'];T=len(v['hours']);n=len(us)
for u in us:
    for k in ['p0','c','K','m','M','SU','SD','RU','RD','fixed_cost']:u[k]=F(u[k])
    u['response']=list(map(F,u['response']))
load=list(map(F,v['D']));need=list(map(F,v['R']))
masks=list(product([0,1],repeat=n));inc=tuple(u['x0'] for u in us);order=sorted(range(n),key=lambda i:(us[i]['c'],i))
def hour(t,s,kind):
    lim=[b*u['M'] for b,u in zip(s,us)]
    req=F(0) if kind=='noreserve' else need[t]
    if any(b and not u['available'][t] for b,u in zip(s,us)):return
    if sum(lim)<load[t]+req:return
    outputs=[b*u['m'] for b,u in zip(s,us)]
    ceilings=[min(u['response'][t]*b,lim[i]-outputs[i]) for i,(b,u) in enumerate(zip(s,us))]
    if kind=='qualified' and sum(ceilings)<req:return
    for i in order:
        gap=max(F(),load[t]-sum(outputs));add=lim[i]-outputs[i]
        if kind=='qualified':
            slack=sum(ceilings)-req
            add=min(add,lim[i]-outputs[i]-ceilings[i]+slack)
        extra=min(gap,add);outputs[i]+=extra
        ceilings[i]=min(ceilings[i],lim[i]-outputs[i])
    if sum(outputs)<load[t]:return
    reserves=[F()]*n
    remainder=req if kind=='qualified' else max(F(),load[t]+req-sum(outputs))
    for i in reversed(order):
        reserves[i]=min(remainder,ceilings[i] if kind=='qualified' else lim[i]-outputs[i]);remainder-=reserves[i]
    if remainder:return
    obj=sum(u['c']*p+b*u['fixed_cost'] for u,p,b in zip(us,outputs,s))
    return obj,outputs,reserves
def solve(kind,charge_first=False):
    stage=[{s:a for s in masks if (a:=hour(t,s,kind)) is not None} for t in range(T)]
    parents=[];prev={inc:F()};allscore=F();prevall=inc;allvalid=True
    for t,tab in enumerate(stage):
        st={};val={}
        for s,(e,_,_) in tab.items():
            z=(sum(u['K'] for u,new,old in zip(us,s,last) if new>old) for last in prev)
            options=zip(prev,prev.values(),z)
            vv,last=min((v+e+(fee if t or charge_first else 0),last) for last,v,fee in options)
            st[s]=last;val[s]=vv
        parent=st;parents.append(parent);prev=val
        av=tuple(int(u['available'][t]) for u in us)
        if av not in tab:allvalid=False
        elif allvalid:allscore+=tab[av][0]+sum(u['K'] for u,b,a in zip(us,av,prevall) if b>a and (t or charge_first))
        prevall=av
    opt,s=min((y,s) for s,y in prev.items());rev=[]
    for t in reversed(range(T)):
        obj,p,r=stage[t][s];rev.append(dict(hour=t+1,x=s,p=p,reserve=r));s=parents[t][s]
    sched=list(reversed(rev))
    return dict(objective=opt,solution=sched,sum_independent_periods_lower_bound=sum(min(v[0] for v in tab.values()) for tab in stage),all_available_obj=allscore if allvalid else None,feasible_stage_masks=list(map(len,stage)))
if __name__=='__main__':
    start=time.monotonic();ans={}
    for k in ('qualified','native','noreserve'):
        ans[k]=solve(k);print(k,float(ans[k]['objective']),float(ans[k]['sum_independent_periods_lower_bound']),[r['x'] for r in ans[k]['solution']][18:23],flush=True)
    ans['qualified_initial_start_cost_sensitivity']=solve('qualified',True)
    ans['elapsed_s']=time.monotonic()-start;ans['input_sha256']=hashlib.sha256((P/'input.json').read_bytes()).hexdigest()
    (P/'solution.json').write_text(json.dumps(ans,indent=2,default=str)+'\n')
