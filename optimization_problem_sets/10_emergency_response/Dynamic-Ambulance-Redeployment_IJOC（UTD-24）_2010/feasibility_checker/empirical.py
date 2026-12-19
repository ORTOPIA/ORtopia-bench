"""Independent primal checks for the registered empirical instance."""
import json
import math
from collections import Counter
import numpy as np,math
try:
    from numba import njit
except ImportError:
    # Same event logic in the isolated standard interpreter. Acceleration is optional.
    def njit(**_):
        return lambda f:f
@njit(cache=False)
def norm(a,b):
    return math.sqrt(a*a+b*b)
@njit(cache=False)
def replay(coords,bases,ticks,zones,prior,starts,bits,force,rep,initial):
    N=len(coords);count=len(starts)-1
    result=np.zeros(count)
    totals=np.zeros(7,dtype=np.int64)
    # positions refer to the active scene, base slot or current journey.
    for sim in range(count):
        trial=sim//rep
        s=trial%8;avail=(trial//8)%6;focus=trial//48
        st=np.empty(7,dtype=np.int64);end=np.empty(7);pos=np.zeros(7,dtype=np.int64)
        origin=np.zeros(7);when=np.zeros(7);urg=np.zeros(7,dtype=np.int64)
        for i in range(7):
            if i==0:st[i]=5;end[i]=0.
            elif i==1:
                st[i]=3;pos[i]=focus;end[i]=(s+.5)*3.75
            elif i<2+avail:
                st[i]=0;end[i]=1e20;pos[i]=initial[focus,i-2]
            else:
                st[i]=4;pos[i]=(focus+i*53+trial)%N
                vx,vy=coords[pos[i]]
                end[i]=norm(vx,vy)*.1*(i-1)
        lo=starts[sim];hi=starts[sim+1];cur=lo;prev=0.;first=True;busy=0
        pending=np.empty(8,dtype=np.int64);size=0
        while prev<=180.:
            car=0
            for i in range(1,7):
                if end[i]<end[car]:car=i
            now=end[car]
            if cur<hi and ticks[cur]*1e-6<now:
                now=ticks[cur]*1e-6
                totals[0]+=1
                if busy+size<8:
                    pending[size]=cur;size+=1
                    if size>1:totals[5]+=1
                else:totals[1]+=1
                cur+=1
            elif now>1e10:break
            else:
                step=st[car]
                if step==1:st[car]=0;end[car]=1e20
                elif step==2:
                    busy-=1;totals[2]+=1
                    if urg[car]<=2 and now-when[car]>8:
                        result[sim]+=.999**prev;totals[3]+=1
                    st[car]=3;end[car]=now+30
                elif step==3:
                    vx,vy=coords[pos[car]]
                    st[car]=4;end[car]=now+norm(vx,vy)/.5
                elif step==4:
                    st[car]=5;end[car]=now+10.
                elif step==5:
                    k=0;partner=-1
                    for i in range(7):
                        if st[i]<=1:k+=1
                        if st[i]==3 and partner<0:partner=i
                    if partner<0:idx=N*48+k
                    else:
                        bin0=max(0,min(7,int((end[partner]-now)/3.75)))
                        idx=(pos[partner]*6+k)*8+bin0
                    if first and idx!=trial:raise ValueError('warm state')
                    if not first:totals[4]+=1
                    dest=force if first and force>=0 else bits[idx]
                    first=False
                    pos[car]=dest;origin[car]=now
                    st[car]=1;end[car]=now+norm(bases[dest,0],bases[dest,1])/.5
                else:raise ValueError('event calendar')
            if now>180.:break
            while size:
                q=0
                for j in range(1,size):
                    if prior[pending[j]]<prior[pending[q]] or (prior[pending[j]]==prior[pending[q]] and pending[j]<pending[q]):q=j
                cand=pending[q];x,y=coords[zones[cand]]
                best=1.e30;which=-1
                for i in range(7):
                    if st[i]>1:continue
                    a,b=bases[pos[i]]
                    frac=1. if st[i]==0 else (now-origin[i])/(end[i]-origin[i])
                    dist=norm(x-frac*a,y-frac*b)
                    if dist<best:which=i;best=dist
                if which<0:break
                if st[which]==1:totals[6]+=1
                for j in range(q+1,size):pending[j-1]=pending[j]
                size-=1;busy+=1;st[which]=2;end[which]=now+best/.5
                pos[which]=zones[cand];when[which]=ticks[cand]*1e-6;urg[which]=prior[cand]
            prev=now
    return result,totals



def setup(d):
    import numpy as np
    rows=d['zones'];rep=d['rep'];N=len(rows);rng=np.random.Generator(np.random.PCG64(d['seed']))
    pos=np.array([r[1:3]for r in rows],float);w=np.array([r[3]for r in rows]).flatten()
    C=rng.poisson(sum(w)*180/525600,N*48*rep)
    off=np.r_[0,np.cumsum(C)].astype(np.int64)
    ticks=rng.integers(1,180000001,size=off[-1],dtype=np.int64)
    ids=np.searchsorted(np.cumsum(w),rng.integers(0,sum(w),size=off[-1],dtype=np.int64),side='right')
    order=np.argsort(np.repeat(np.arange(len(C),dtype=np.int64),C)*200000000+ticks,kind='stable')
    args=(pos,np.array(d['bases']),ticks[order],ids[order]//7,ids[order]%7,off)
    def evaluate(x,force=-1):return replay(*args,np.asarray(x,dtype=np.int64),force,rep,np.asarray(d['initial'],dtype=np.int64))
    return evaluate

def evaluate(d,v):
    assert type(v) is dict and set(v) == {"policy"}
    bits = v["policy"]
    assert type(bits) is list and len(bits) == d["fields"]["policy"]
    lo,hi,rule = d["domain"]["policy"]
    assert rule == "int" and all(type(t) is int and lo <= t <= hi for t in bits), "Invalid base selection"
    for p in range(0,len(bits)-7,8):
        for k in range(p,p+6):
            assert bits[k] == bits[k+1] or bits[k+1] == bits[k+2], "Unstable decision"
    vals,stats = setup(d)(bits)
    return math.fsum(vals)/len(vals)



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0526-R2-PGH-EMS-MDP') != 'P0526-R2-PGH-EMS-MDP':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, dict) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "Empirical EMS policy replay on the registered simulated paths",
            "optimality_checked": False, "value": score}
