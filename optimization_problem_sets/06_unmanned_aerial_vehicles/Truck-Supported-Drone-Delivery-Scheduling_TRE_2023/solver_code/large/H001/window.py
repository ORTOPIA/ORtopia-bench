"""P0189 asynchronous sortie rescheduling between synchronized truck stops.
Imported as a local improvement operation by batch.py and ruin.py.
Search uses a restricted beam. Only full strict checker evaluations are upper bounds.
"""
from verify import *
import time,math
from numba import njit
sys.path.insert(0,str(ORIG))
import base
d,a=load()
decode,encode,T,F,due=base.tools(TASK['id'],d,a)
def cost(rr,oo,ll):
    return sum(base.price.py_func(r,o,l,T,F,due) for r,o,l in zip(rr,oo,ll))+9.8

@njit(cache=True)
def step(r,o,L,lo,hi,s,ts,T,F,due,B,bias,risk,credit=0.):
    # Segment endpoints are rendezvous with both drones back.
    M=len(s);n=len(ts)
    minf=np.empty(n)
    for j in range(n):minf[j]=np.min(F[:,ts[j]])
    t0=0.;sa=0.;sb=0.;prefix=0.;ref=0.
    suffix_lag=np.empty(2*L)
    nl=0
    for i in range(L):
        if i==lo:t0=prefix
        if i==hi:prefix=0.
        u=r[i];v=r[i+1]
        x=o[i,0];y=o[i,1]
        if x>=0 and (i==0 or x!=o[i-1,0]):
            sa=prefix+F[u,x]
            if lo<=i<hi:ref+=.83*F[u,x]+1.95*max(0.,sa-due[x])
            if i>=hi:suffix_lag[nl]=due[x]-sa;nl+=1
        if y>=0 and (i==0 or y!=o[i-1,1]):
            sb=prefix+F[u,y]
            if lo<=i<hi:ref+=.83*F[u,y]+1.95*max(0.,sb-due[y])
            if i>=hi:suffix_lag[nl]=due[y]-sb;nl+=1
        prefix+=T[u,v]
        if lo<=i<hi:ref+=1.18*T[u,v]
        if x>=0 and (i==L-1 or x!=o[i+1,0]):
            if lo<=i<hi:ref+=.83*F[v,x]
            prefix=max(prefix,sa+F[v,x])
        if y>=0 and (i==L-1 or y!=o[i+1,1]):
            if lo<=i<hi:ref+=.83*F[v,y]
            prefix=max(prefix,sb+F[v,y])
        if i+1==hi:old_exit=prefix
    slack=np.sort(suffix_lag[:nl])
    cdf=np.zeros(nl+1)
    for j in range(nl):cdf[j+1]=cdf[j]+slack[j]
    q=np.searchsorted(slack,old_exit)
    ref+=1.95*(q*old_exit-cdf[q])
    # Encode active drone as 1..n, 0 = none. A stop with neither
    # a landing nor a takeoff can be bypassed by the metric truck.
    masks=1<<n
    flight=np.zeros((M,n+1));road=np.zeros((M,M))
    for i in range(M):
        for j in range(n):flight[i,j+1]=F[s[i],ts[j]]
        for j in range(M):road[i,j]=T[s[i],s[j]]
    rest=np.zeros(masks);estimate=np.zeros((masks,M))
    for b in range(masks):
        for j in range(n):
            if (b>>j)&1:
                rest[b]+=.83*2*minf[j]
                for i in range(M):
                    det=max(0.,flight[i,j+1]+flight[1,j+1]-.16-.39*road[i,1])
                    estimate[b,i]+=.83*2*minf[j]+bias*(.22+.68*det)
    # Precompute legal launch sets for a mask and open flight.
    maxs=1+n+n*(n-1)//2
    choices=np.zeros((masks,maxs,4),np.int32)
    lengths=np.zeros((masks,2),np.int32)
    for b in range(masks):
        ix=1
        choices[b,0,0]=b
        for j in range(n):
            if b&(1<<j):
                choices[b,ix,0]=b^(1<<j);choices[b,ix,1]=j+1;ix+=1
        lengths[b,1]=ix
        for j in range(n):
            if not (b&(1<<j)):continue
            for k in range(j+1,n):
                if b&(1<<k):
                    choices[b,ix,0]=b^(1<<j)^(1<<k)
                    choices[b,ix,1]=j+1;choices[b,ix,2]=k+1;ix+=1
        lengths[b,0]=ix
    K=min(2*n+1,hi-lo+4)
    # State fields: remaining mask, site, pending, must_launch, active A/B, predecessor
    si=np.zeros((K+1,B,7),np.int32)
    sf=np.zeros((K+1,B,3))
    vu=np.zeros((K+1,B),np.int64)
    si[0,0,0]=masks-1
    sf[0,0,0]=t0
    vu[0,0]=1
    count=1
    NN=M*(n+1)*masks*2
    scores=np.full(NN,1e30)
    indices=np.empty(NN,np.int32)
    entries=np.empty((NN,7),np.int32);ef=np.empty((NN,3))
    touched=np.empty(NN,np.int64)
    best=ref+credit;last=-1;depth=0;lx=0;ly=0
    for k in range(K):
        nt=0
        for ix in range(count):
            b,u,p,need=si[k,ix,0],si[k,ix,1],si[k,ix,2],si[k,ix,3]
            t,land,paid=sf[k,ix,0],sf[k,ix,1],sf[k,ix,2]
            used=vu[k,ix]
            for q in range(need,lengths[b,int(p>0)]):
                rem=choices[b,q,0]
                x=choices[b,q,1]
                y=choices[b,q,2]
                z=paid
                tx=0.;ty=0.
                if x:
                    tx=t+flight[u,x];z+=.83*flight[u,x]+1.95*max(0.,tx-due[ts[x-1]])
                if y:
                    ty=t+flight[u,y];z+=.83*flight[u,y]+1.95*max(0.,ty-due[ts[y-1]])
                if p:
                    y=x;ty=tx
                    x=p;tx=land
                if z+1.18*road[u,1]+rest[rem]>=best-1e-9:continue
                for v in range(1,M):
                    if (used>>v)&1:continue
                    if v==1 and rem:continue
                    if k+1==K and v!=1:continue
                    tm=t+road[u,v]
                    cv=z+1.18*road[u,v]
                    if cv+1.18*road[v,1]+rest[rem]>=best-1e-9:continue
                    # land all, only y, or only x.
                    for stay in range(1+(x!=0)+(y!=0)):
                        if stay and v==1:continue
                        if stay and not y and not rem:continue
                        arrival=tm;fee=cv;ongoing=0;deadline=0.
                        if x and stay!=1:
                            arrival=max(arrival,tx+flight[v,x]);fee+=.83*flight[v,x]
                        elif x:ongoing=x;deadline=tx
                        if y and stay!=2:
                            arrival=max(arrival,ty+flight[v,y]);fee+=.83*flight[v,y]
                        elif y:ongoing=y;deadline=ty
                        finish=arrival+road[v,1]
                        q1=np.searchsorted(slack,finish)
                        tail=1.95*(q1*finish-cdf[q1])
                        if v==1:
                            val=fee+tail
                            if val<best-1e-9:
                                best=val;last=ix;depth=k+1;lx=x;ly=y
                            continue
                        duecost=.83*minf[ongoing-1] if ongoing else 0.
                        if fee+rest[rem]+duecost+tail+1.18*road[v,1]>=best-1e-9:continue
                        must=int((not x) or (stay!=0 and not y))
                        if must and not rem:continue
                        key=((rem*(n+1)+ongoing)*M+v)*2+must
                        # Ranking is heuristic only. Every complete path is replayed exactly.
                        score=fee+estimate[rem,v]+1.18*road[v,1]+tail+risk*(finish-t0)
                        if ongoing:
                            score+=duecost+.35*max(0.,flight[v,ongoing]+flight[1,ongoing]-.39*road[v,1]-.16)
                            score+=risk*max(0.,deadline+flight[v,ongoing]-arrival)
                        if score>=scores[key]-1e-10:continue
                        if scores[key]>1e29:indices[nt]=key;nt+=1
                        scores[key]=score
                        entries[key,0]=rem;entries[key,1]=v;entries[key,2]=ongoing;entries[key,3]=must
                        entries[key,4]=x;entries[key,5]=y;entries[key,6]=ix
                        ef[key,0]=arrival;ef[key,1]=deadline;ef[key,2]=fee
                        touched[key]=used|(1<<v)
        if not nt:break
        count=min(nt,B)
        if nt>B:
            chosen=np.argpartition(scores[indices[:nt]],B-1)[:B]
        else:chosen=np.arange(nt)
        for ii in range(count):
            key=indices[chosen[ii]]
            for j in range(7):si[k+1,ii,j]=entries[key,j]
            for j in range(3):sf[k+1,ii,j]=ef[key,j]
            vu[k+1,ii]=touched[key]
        for ii in range(nt):scores[indices[ii]]=1.e30
    if last<0:return L,credit
    sr=np.empty(depth+1,np.int32)
    so=np.full((depth,2),-1,np.int32)
    sr[depth]=s[1];sr[0]=s[0]
    so[depth-1,0]=lx;so[depth-1,1]=ly
    for j in range(depth-1,0,-1):
        sr[j]=s[si[j,last,1]]
        so[j-1,0]=si[j,last,4];so[j-1,1]=si[j,last,5]
        last=si[j,last,6]
    # Recolor intervals consistently, avoiding an airborne drone changing identity.
    for j in range(depth):
        if j>0 and ((so[j,0] and so[j,0]==so[j-1,1]) or (so[j,1] and so[j,1]==so[j-1,0])):
            so[j,0],so[j,1]=so[j,1],so[j,0]
    delta=depth-(hi-lo)
    if delta:
        r[hi+delta:L+delta+1]=r[hi:L+1].copy()
        o[hi+delta:L+delta]=o[hi:L].copy()
    for j in range(depth):
        r[lo+j]=sr[j]
        for h in range(2):
            elem=so[j,h]
            o[lo+j,h]=ts[elem-1] if elem else -1
    return L+delta,best-ref

def checkpoints(o,L):
    return [0]+[j for j in range(1,L) if not np.any((o[j-1]==o[j])&(o[j]>=0))]+[L]
def jobs(o,i,j):
    customers=np.unique(o[i:j])
    return customers[customers>=0]
def candidates(r,L,i,j,ts,degree,rng):
    s=[int(r[i]),int(r[j])]
    used=set(r[:i+1])|set(r[j:L+1])|set([0,len(T)-1])
    for z in r[i+1:j]:s.append(int(z));used.add(z)
    for z in ts:
        for v in np.argsort(F[:,z])[:degree]:
            if v not in used:s.append(int(v));used.add(v)
    for w in r[i:j+1]:
        for v in np.argsort(T[w])[1:3]:
            if v not in used:s.append(int(v));used.add(v)
    if len(s)>59:
        fixed=2+j-i-1
        s=s[:fixed]+list(rng.choice(s[fixed:],59-fixed,replace=False))
    return np.asarray(s,np.int32)


