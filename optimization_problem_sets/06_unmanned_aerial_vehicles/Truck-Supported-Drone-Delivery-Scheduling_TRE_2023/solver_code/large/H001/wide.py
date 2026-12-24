"""Sparse beam with early launch priority over large synchronized windows."""
from micro import *
@njit(cache=True)
def beam(r,o,L,lo,hi,s,ts,T,F,due,B,bias,risk,horizon,credit,shadow):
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
    # Pre-price unserved partial masks in 4-job chunks. The deadline estimate
    # uses the faster drone's direct trip and the truck's maximum progress
    # toward a future launching point. No estimated amount enters the score
    # used for final reporting or acceptance.
    chunks=(n+3)//4
    tbl=np.zeros((M,96,chunks,16))
    opt=np.zeros((horizon+1,horizon+1,2),np.int32)
    offer=np.empty(horizon+2,np.int32)
    old=np.empty(n)
    for i in range(n):
        old[i]=.83*minf[i]*2+.4
        c=ts[i]
        first=-1;last=-1
        for z in range(lo,hi):
            if o[z,0]==c or o[z,1]==c:
                if first<0:first=z
                last=z
        if first>=0:old[i]=.83*(F[r[first],c]+F[r[last+1],c])
    unit=max(.095,(old_exit-t0+2.)/95.)
    for u0 in range(M):
        for g in range(96):
            tick=t0+unit*g
            for z in range(chunks):
                for j in range(4):
                    i=z*4+j
                    if i>=n:break
                    v0=flight[u0,i+1]
                    delta=due[ts[i]]-tick-v0
                    outbound=max(minf[i],v0-.67*max(0.,delta))
                    floorcost=.83*(outbound+minf[i])
                    det=max(0.,v0+flight[1,i+1]-.16-.385*road[u0,1])
                    alt=(1.-shadow)*(.83*2*minf[i]+.58*det)+shadow*old[i]
                    future=max(floorcost,alt)+1.95*max(0.,-delta)+bias
                    for b0 in range(1<<j):
                        tbl[u0,g,z,b0+(1<<j)]=tbl[u0,g,z,b0]+future
    K=min(2*n+1,hi-lo+4)
    # State fields: remaining mask, site, pending, must_launch, active A/B, predecessor
    si=np.zeros((K+1,B,7),np.int32)
    sf=np.zeros((K+1,B,3))
    vu=np.zeros((K+1,B),np.int64)
    si[0,0,0]=masks-1
    sf[0,0,0]=t0
    vu[0,0]=1
    count=1
    NN=1<<18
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
            # Launch either one or two jobs from among the next few in
            # prior launch order. Reserve at least one urgent remote job.
            h=0;urgent=-1;when=1.e15;remaining=0.
            for j in range(n):
                if not (b&(1<<j)):continue
                remaining+=1.66*minf[j]
                if h<horizon:
                    offer[h]=j+1;h+=1
                elif due[ts[j]]-flight[u,j+1]<when:
                    when=due[ts[j]]-flight[u,j+1];urgent=j+1
            if urgent>0 and when<t+2.0:
                offer[h]=urgent;h+=1
            for q in range(need,1+h+(0 if p else h*(h-1)//2)):
                rem=b;base_air=remaining;x=0;y=0
                if q>0:
                    if q<=h:x=offer[q-1]
                    else:
                        n0=q-h-1;i0=0
                        while n0>=h-i0-1:
                            n0-=h-i0-1;i0+=1
                        x=offer[i0];y=offer[i0+1+n0]
                    rem=rem^(1<<(x-1));base_air-=1.66*minf[x-1]
                    if y:rem=rem^(1<<(y-1));base_air-=1.66*minf[y-1]
                z=paid
                tx=0.;ty=0.
                if x:
                    tx=t+flight[u,x];z+=.83*flight[u,x]+1.95*max(0.,tx-due[ts[x-1]])
                if y:
                    ty=t+flight[u,y];z+=.83*flight[u,y]+1.95*max(0.,ty-due[ts[y-1]])
                if p:
                    y=x;ty=tx
                    x=p;tx=land
                if z+1.18*road[u,1]+base_air>=best-1e-9:continue
                for idx in range(1,M):
                    v=idx
                    if (used>>v)&1:continue
                    if v==1 and rem:continue
                    if k+1==K and v!=1:continue
                    tm=t+road[u,v]
                    cv=z+1.18*road[u,v]
                    if cv+1.18*road[v,1]+base_air>=best-1e-9:continue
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
                        if fee+base_air+duecost+tail+1.18*road[v,1]>=best-1e-9:continue
                        must=int((not x) or (stay!=0 and not y))
                        if must and not rem:continue
                        rawkey=np.int64(((rem*(n+1)+ongoing)*M+v)*2+must)
                        key=((rawkey*np.int64(2654435761))&np.int64(4294967295))>>14
                        score=fee+1.18*road[v,1]+tail+risk*(finish-t0)
                        g=min(95,int((arrival-t0)/unit))
                        for z0 in range(chunks):
                            score+=tbl[v,g,z0,(rem>>(z0*4))&15]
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

def segments(o,L,targets,max_jobs=18):
    cp=checkpoints(o,L)
    out=[]
    for i,lo in enumerate(cp[:-1]):
        for hi in cp[i+1:]:
            ts=jobs(o,lo,hi)
            if len(ts)>max_jobs:break
            if len(ts)<4:continue
            gain=sum(int(c in targets) for c in ts)
            if gain:out.append((gain,lo,hi,len(ts)))
    return out
def rebeam(rr,oo,ll,rng,seed,count=8,width=340):
    # Target expensive and near-due flights. Keep the incumbent's customer
    # list per window, while allowing the launch and landing order to change.
    scores=[]
    for stage in range(count):
        k=[1,0,1,1,0,1,0,0][stage%8]
        target=([64,1,97,74,45,41],[17,103,123,98,73,126,46,133])[1-k]
        if stage>=4 and seed%3==1:target=([11,135,128,53,55,121],[75,67,133,129,15,49,88])[1-k]
        win=segments(oo[k],ll[k],target)
        if not win:continue
        want=[12,10,14,8,15][(seed+stage)%5]
        _,lo,hi,n=max(win,key=lambda v: .54*v[0]-.18*abs(v[3]-want)+rng.uniform(0,.93))
        ts=[]
        for i in range(lo,hi):
            for c in oo[k][i]:
                if c>=0 and int(c) not in ts:ts.append(int(c))
        ts=np.asarray(ts,np.int32)
        s=candidates(rr[k],ll[k],lo,hi,ts,stage%4+2,rng)
        bias=[.19,.32,.47,.11][stage%4]
        risk=[.36,.16,.03,.52,.1][(stage+seed)%5]
        shadow=[.2,.5,.73][(stage+2*seed)%3]
        h=4+(stage+seed)%3
        initial=cost(rr,oo,ll)
        new,delta=beam(rr[k],oo[k],int(ll[k]),int(lo),int(hi),s,ts,T,F,due,width,bias,risk,h,0.,shadow)
        ll[k]=new
        if delta<-1.e-9:
            actual=cost(rr,oo,ll)
            assert abs(actual-initial-delta)<1.e-7
        scores.append(dict(k=k,left=lo,right=hi,orders=n,horizon=h,delta=delta))
    return scores



