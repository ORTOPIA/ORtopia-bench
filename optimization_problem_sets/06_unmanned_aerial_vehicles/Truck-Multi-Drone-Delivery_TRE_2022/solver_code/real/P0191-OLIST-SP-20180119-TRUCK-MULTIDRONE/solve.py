"""Label-setting on synchronized stops. Stop operations follow an executable dispatch policy."""
from itertools import permutations,combinations,product
from functools import lru_cache
from pathlib import Path
import math,json
p=Path(__file__).resolve().parent
def solve(d):
    C=d['C'];CU=d['C_U'];V=d['V'];U=d['U'];S=d['S'];end=d['end'];M=d['M'];final=S[-1]
    def at(k,*v):return d[k][','.join(map(str,v))]
    @lru_cache(None)
    def step(i,k,flight):
        best=None;H=at('H',i);G=at('G',k)
        for launch in permutations(flight):
            for recover in permutations(flight):
                # Assign two distinct physical drone IDs in launch order.
                tick={j:(n+1)*H for n,j in enumerate(launch)}
                depart=len(launch)*H;arrive=depart+at('RT',i,k);finish=arrive;recover_at={};ok=True
                for j in recover:
                    u=launch.index(j);ready=tick[j]+at('RU',i,j,k,u)+at('VU',j)
                    start=max(finish,ready)
                    if start-tick[j]>at('E',i,j,k,u):ok=False;break
                    recover_at[j]=start;finish=start+G
                if not ok:continue
                service=at('VT',k) if k in C else 0
                record=dict(i=i,k=k,l=list(launch),r=list(recover),depart=depart,arrive=arrive,launch_at=tick,recovery_at=recover_at,truck_begin=finish,elapsed=finish+service)
                if best is None or record['elapsed']<best['elapsed']:best=record
        return best
    @lru_cache(None)
    def dp(i,remaining,f_used,stage):
        if stage==final:return (0,[]) if i==end and not remaining else (math.inf,[])
        cand=[end] if i==end else [*remaining,*([] if f_used else [end-1]),end]
        best=(math.inf,[])
        for k in cand:
            rest=set(remaining)-{k};air=sorted(rest.intersection(CU))
            for m in range(min(len(U),len(air))+1):
                for flight in combinations(air,m):
                    if k==end and (rest-set(flight))-set(CU):continue
                    seg=step(i,k,flight)
                    if seg is None:continue
                    v,path=dp(k,tuple(sorted(rest-set(flight))),f_used or k==end-1,stage+1)
                    if v+seg['elapsed']<best[0]:best=(v+seg['elapsed'],[seg,*path])
        return best
    cost,path=dp(0,tuple(C),False,0);assert math.isfinite(cost)
    coords={};vals={};route=[0]+[s['k'] for s in path]
    for fam,axes in [('y',[V,S]),('x',[C,U,S]),('w',[C,C,S]),('aT',[S]),('dT',[S]),('aU',[C]),('dU',[C]),('b',[C]),('e',[C])]:
        for key in product(*axes):vals[fam+'['+','.join(map(str,key))+']']=0
    def setv(name,idx,v):vals[name+'['+','.join(map(str,idx))+']']=v
    t=0;events=[[] for s in S]
    for pos,i in enumerate(route):setv('y',(i,pos),1)
    for pos,seg in enumerate(path):
        k=seg['k'];setv('dT',(pos,),t+seg['depart']);setv('aT',(pos+1,),t+seg['arrive'])
        for u,j in enumerate(seg['l']):
            setv('x',(j,u,pos),1);setv('dU',(j,),t+seg['launch_at'][j]);events[pos].append(j)
        for j in seg['r']:
            setv('aU',(j,),t+seg['recovery_at'][j]);events[pos+1].append(j)
        if k in C:
            setv('b',(k,),t+seg['truck_begin']);setv('e',(k,),t+seg['elapsed']);events[pos+1].append(k)
        t+=seg['elapsed']
    setv('dT',(final,),t)
    for pos,items in enumerate(events):
        for i,j in combinations(items,2):setv('w',(i,j,pos),1)
    assert t==cost
    vals['completion']=t
    return dict(status='feasible',objective_seconds=t,route=route,segments=path,decisions=vals,states=dp.cache_info().currsize)
if __name__=='__main__':
    sol=solve(json.loads((p/'instance.json').read_bytes())['model_data'])
    (p/'solution.json').write_text(json.dumps(sol,separators=(',',':'))+'\n')
