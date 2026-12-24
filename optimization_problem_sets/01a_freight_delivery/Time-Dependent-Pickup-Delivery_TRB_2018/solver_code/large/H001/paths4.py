"""Multi-vehicle paths with distinct owners and disjoint free requests.
A label ending with released job j may hand it off to exactly one new owner.
The beam is a search heuristic. Each returned chain is checked as a complete change.
"""
from improve161 import *
@njit(cache=True)
def paths(init,rows,owner,anchor,ext,gain,width,levels):
    L=len(rows)
    need=np.full(L,-2,dtype=np.int64)
    drops=np.full((L,19),-1,dtype=np.int16)
    free=np.zeros((L,11),dtype=np.int64)
    stamp=np.full(n,-1,dtype=np.int64)
    compact=np.zeros(L,dtype=np.int64)
    size=0
    for r in range(L):
        if ext[r]>1 or gain[r]<-24.:continue
        want=-1;vehicle=anchor[r]
        for j in range(1,rows[r,0]+1):
            x=rows[r,j]
            if x<n:
                stamp[x]=r
                if owner[x]==36:
                    free[r,x//60]|=np.int64(1)<<(x%60)
                elif owner[x]!=vehicle:want=x
        d=0
        for j in range(1,init[vehicle,0]+1):
            x=init[vehicle,j]
            if x<n and stamp[x]!=r:drops[r,d]=x;d+=1
        if d==0 and gain[r]<=0:continue
        need[r]=want;compact[size]=r;size+=1
    score0=np.full((n,width),-1.e9);score1=score0.copy()
    owners0=np.zeros((n,width),dtype=np.int64);owners1=owners0.copy()
    busy0=np.zeros((n,width,11),dtype=np.int64);busy1=busy0.copy()
    seq0=np.full((n,width,levels),-1,dtype=np.int64);seq1=seq0.copy()
    best=0.;choice=np.full(levels,-1,dtype=np.int64)
    for h in range(levels):
        score1.fill(-1.e9)
        kept=0
        for t in range(size):
            r=compact[t]
            x=need[r]
            if (h==0)!=(x<0):continue
            flag=1<<anchor[r]
            for b in range(width if h>0 else 1):
                owners=flag;val=gain[r]
                if h:
                    if score0[x,b]<-1.e7 or (owners0[x,b]&flag):continue
                    collision=False
                    for col in range(11):
                        if free[r,col]&busy0[x,b,col]:collision=True;break
                    if collision:continue
                    owners|=owners0[x,b];val+=score0[x,b]
                if val>best+1.e-7:
                    best=val;choice.fill(-1)
                    for z in range(h):choice[z]=seq0[x,b,z]
                    choice[h]=r
                if h+1==levels or val < -25:continue
                for a in range(19):
                    y=drops[r,a]
                    if y<0:break
                    slot=0
                    for z in range(width):
                        if score1[y,z]>-1.e7 and owners1[y,z]==owners:slot=z;break
                        if score1[y,z]<score1[y,slot]:slot=z
                    if val<=score1[y,slot]+1.e-8:continue
                    kept+=1
                    score1[y,slot]=val;owners1[y,slot]=owners
                    for col in range(11):
                        busy1[y,slot,col]=free[r,col] | (busy0[x,b,col] if h else 0)
                    for z in range(h):seq1[y,slot,z]=seq0[x,b,z]
                    seq1[y,slot,h]=r
        if not kept:break
        score0,score1=score1,score0
        owners0,owners1=owners1,owners0
        busy0,busy1=busy1,busy0
        seq0,seq1=seq1,seq0
    return choice[choice>=0],best


