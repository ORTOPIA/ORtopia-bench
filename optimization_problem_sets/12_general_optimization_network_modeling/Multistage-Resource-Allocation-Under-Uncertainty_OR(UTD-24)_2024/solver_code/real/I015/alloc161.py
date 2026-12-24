"""Try exactly balanced small clusters, committing only real improvements."""
from graph161 import *
from itertools import product
import psutil
from collections import defaultdict

def options(plan,lim,radius=1):
    result=[]
    for u,(x,y) in enumerate(plan):
        for i,j in product(range(-radius,radius+1),repeat=2):
            if not (i or j):continue
            if x+i>=-lim[u,0] and y+j>=-lim[u,1] and x+y+i+j<=lim[u,2]:
                result.append((u,i,j))
    return np.asarray(result,np.int32)

def ranked(ops,scores,rng,round_id):
    groups=defaultdict(list)
    for (u,a,b),g in zip(ops,scores):
        groups[(int(a),int(b))].append((int(g),rng.random(),int(u)))
    for v in groups.values():v.sort(reverse=True)
    groups={k:v for k,v in groups.items()}
    cycles=[(k,(-k[0],-k[1])) for k in groups if k>(0,0) and (-k[0],-k[1]) in groups]
    cycles += [((1,0),(-1,1),(0,-1)),((-1,0),(1,-1),(0,1))]
    candidates=[]
    for ks in cycles:
        if not all(k in groups for k in ks):continue
        n=28 if len(ks)==2 else 8
        for cc in product(*(groups[k][:n] for k in ks)):
            g=sum(c[0] for c in cc)
            if g<(-4 if round_id>=2 else -1):continue
            if len(set(c[2] for c in cc))!=len(ks):continue
            moves=tuple((c[2],*k) for c,k in zip(cc,ks))
            candidates.append((g,rng.random(),moves))
    candidates.sort(reverse=True)
    return candidates

def optimize(seconds):
    start=time.perf_counter()
    def elapsed():return round(time.perf_counter()-start,2)
    print('free memory GB',psutil.virtual_memory().available/1e9,flush=True)
    check(psutil.virtual_memory().available>1.8e9,'Use day streaming on memory-constrained host')
    raw=data_init()
    h,z,rows,st,lookup,lim,w=raw
    source,plan,mask=start_candidate(st)
    validate(plan,lim)
    days={}
    current=0
    for key in rows:
        d,loss,_=graph_day(raw,key,plan,mask)
        check(bytestr(d.actions)==source['decisions']['actions'][key],key)
        current+=loss
        days[key]=d
    print('baseline verified',current,'elapsed',elapsed(),flush=True)
    rng=np.random.default_rng(820161)
    empty=np.empty(0,np.int32)
    token=1
    history=[]
    initial=current
    for step in range(20):
        if elapsed()>seconds-14:break
        t0=current
        radius=2 if step in (3,7,11,15,19) else 1
        ops=options(plan,lim,radius)
        gains=np.zeros(len(ops),np.int64)
        for day in days.values():
            gains+=eval_options(day,w,mask,token,ops,empty)
            token+=len(ops)
        candidates=ranked(ops,gains,rng,step)
        print('step',step,'radius',radius,'ops',len(ops),'balanced',len(candidates),
              'max',candidates[0][0] if candidates else None,'elapsed',elapsed(),flush=True)
        accepted=[]
        changed=set()
        tried=0
        for prediction,_,moves in candidates:
            if elapsed()>seconds-4 or tried>=360 or len(accepted)>=42:break
            if any(u in changed for u,_,_ in moves):continue
            val=np.asarray(moves,np.int32)
            marginal=0
            for day in days.values():
                marginal+=delta_loss(day,w,mask,token,val,empty,False)
                token+=1
            tried+=1
            if marginal<=0:continue
            recomputed=0
            for day in days.values():
                recomputed+=delta_loss(day,w,mask,token,val,empty,True)
                token+=1
            check(marginal==recomputed)
            for u,i,j in moves:
                changed.add(u)
                plan[u,0]+=i
                plan[u,1]+=j
            current-=marginal
            accepted.append([moves,prediction,int(marginal)])
        validate(plan,lim)
        history.append(dict(step=step,radius=radius,before=t0,after=current,tried=tried,accepted=accepted,elapsed=elapsed()))
        save('alloc_history.json',history)
        print('tried',tried,'committed',len(accepted),'result',current,'elapsed',elapsed(),flush=True)
        if current<t0:
            actions={key:bytestr(d.actions) for key,d in days.items()}
            publish(st,lim,plan,mask,actions,current,'coupled opening moves')
        if current==t0 and step>=3 and radius==2:break
    if current<initial:
        total=0
        for key,d in days.items():
            verified,loss,_=graph_day(raw,key,plan,mask)
            check(np.array_equal(verified.actions,d.actions),'Full replay mismatch: '+key)
            total+=loss
        check(total==current)
        print('full dense replay',total,'elapsed',elapsed(),flush=True)
    print('final',current,'elapsed',elapsed(),flush=True)
if __name__=='__main__':optimize(min(3800,int(sys.argv[1]) if len(sys.argv)>1 else 130))

