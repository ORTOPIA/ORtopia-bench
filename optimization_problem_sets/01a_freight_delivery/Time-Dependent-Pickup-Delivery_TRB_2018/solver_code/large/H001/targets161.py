"""Build complete replacement routes seeded by high residual requests, aligned pairs,
and short empty links. Every insertion uses propagation of load and FIFO windows.
"""
from improve161 import *
def guidance(init,diag,owner,dual):
    priority=np.asarray(diag['request_value'],float).clip(0,24)
    residual=np.zeros(n)
    residual[owner==36]=priority[owner==36]
    raw=np.array(diag['unserved_priority'],int)
    residual[raw]+=np.linspace(4.,.2,len(raw))*(owner[raw]==36)
    weights=np.zeros(n)
    for rt in diag['routes']:
        weights[np.array(rt['orders'],int)]=rt['slack']
    hot=np.array([weights[r[1:r[0]+1][r[1:r[0]+1]<n]].mean() for r in init])
    hot=np.clip((hot-26.)/14.,0.,1.)
    # Compare combined pickup and delivery directions only when both can fit.
    v=a['xy'][n:]-a['xy'][:n];v/=np.linalg.norm(v,axis=1)[:,None]
    align=v[:,0,None]*v[None,:,0]+v[:,1,None]*v[None,:,1]
    Q=q[:n]
    score=.52*(profit-dual)+.41*residual
    assoc=score[None,:]-.92*D[:n,:n]-.73*D[n:N,n:N]+5*align
    assoc[(Q[:,None]+Q[None,:]>7)|(align<.25)]=-1.e5
    np.fill_diagonal(assoc,-1.e5)
    order=np.argsort(-assoc,axis=1)[:,:8]
    order[np.take_along_axis(assoc,order,axis=1)<-1e4]=-1
    # Adjacent requests can also be paired serially, even if too heavy to share.
    aux=np.maximum(lo[n:N,None]+D[n:N,:n]-hi[None,:n],0.)
    chain=score[None,:]-1.3*D[n:N,:n]-4*aux
    np.fill_diagonal(chain,-1.e5)
    forward=np.argsort(-chain,axis=1)[:,:6]
    reverse=np.argsort(-(chain-score[None,:]+score[:,None]),axis=0)[:6].T
    mates=np.column_stack((order,forward,reverse))
    ranked=np.where(owner==36,profit-dual+.8*residual,-1e4)
    primary=np.unique(np.r_[raw[owner[raw]==36],np.argsort(-ranked)[:78]])
    return residual,hot,mates,primary
@njit(cache=True)
def targeted(init,D,owner,price,residual,hot,mates,primary,seed,steps):
    np.random.seed(seed)
    earliest=np.empty(W);latest=np.empty(W);load=np.empty(W,dtype=np.int64)
    out=np.zeros((75000,40),dtype=np.int16);cnt=0
    for k in range(len(init)):
        original=np.full(W,N,dtype=np.int64)
        m0=init[k,0];original[1:m0+1]=init[k,1:m0+1]
        ids=np.empty(m0//2,dtype=np.int64);amount=0
        for x in original[1:m0+1]:
            if x<n:ids[amount]=x;amount+=1
        for turn in range(int(steps*(.78+.78*hot[k]))):
            if cnt+6>=len(out):return out[:cnt]
            seq=original.copy();m=m0
            if turn<amount:
                m=drop(seq,m,ids[turn])
            else:
                removed=np.random.randint(2,7)
                if np.random.random()<.12:removed=np.random.randint(6,9)
                pivot=np.random.randint(1,m+1)
                for h in range(min(removed,m//2-1)):
                    position=min(m,pivot) if h==0 or np.random.random()<.73 else np.random.randint(1,m+1)
                    m=drop(seq,m,seq[position]%n)
            t0=polish(seq,m,earliest,latest,load,D)
            # Every priority request is tested against these retained jobs.
            p1=np.full(n,-1,dtype=np.int64);p2=p1.copy()
            rank=np.full(n,-1.e6)
            for x in primary:
                ret,i,j=insert(seq,m,earliest,latest,load,x,D)
                if i<0:continue
                p1[x]=i;p2[x]=j
                rank[x]=profit[x]-price[x]-.85*(ret-t0)+residual[x]*(.15+np.random.random())+4*np.random.random()
            if np.max(rank)<-1.e4:continue
            first=0
            for how in range(4):
                if how>0 and how!=2:rank[first]=-1.e6
                first=np.argmax(rank)
                if rank[first]<-1.e4:break
                work=seq.copy();mm=m+2;add(work,m,first,p1[first],p2[first])
                ret=envelope(work,mm,earliest,latest,load)
                used=np.zeros(n,dtype=np.uint8)
                for z in range(1,mm+1):
                    if work[z]<n:used[work[z]]=1
                cross=0;cap=1 if how==0 else (2 if how<3 else 4)
                if how==1 or how==2:
                    # Encourage either a physically aligned second request or
                    # a short successive pickup. Both insertions may interleave.
                    startpos=0 if how==1 else 8
                    stoppos=8 if how==1 else mates.shape[1]
                    top=-1.e6;best=-1;pi=-1;di=-1
                    for z in range(startpos,stoppos):
                        y=mates[first,z]
                        if y<0 or used[y]:continue
                        ty,i,j=insert(work,mm,earliest,latest,load,y,D)
                        if i<0:continue
                        val=profit[y]-price[y]-.82*(ty-ret)+.41*residual[y]+np.random.random()*2
                        if val>top:best=y;top=val;pi=i;di=j
                    if best>=0 and mm<36:
                        add(work,mm,best,pi,di);mm+=2;used[best]=1
                        cross=int(owner[best]!=36 and owner[best]!=k)
                        ret=polish(work,mm,earliest,latest,load,D)
                # Restore useful old requests and refill the released window.
                for refill in range(9):
                    if mm>=36:break
                    beta=.36 if mm>=m0 else .48+np.random.random()
                    price_factor=.45+.60*np.random.random()
                    best=-1;top=-1e6;pi=-1;di=-1
                    for y in range(n):
                        if used[y]:continue
                        foreign=owner[y]!=36 and owner[y]!=k
                        if foreign and cross>=cap:continue
                        t,i,j=insert(work,mm,earliest,latest,load,y,D)
                        if i<0:continue
                        gain=profit[y]-beta*(t-ret)
                        if foreign:gain-=price[y]*price_factor
                        elif owner[y]==36:gain+=residual[y]*.1
                        if mm<m0:gain+=np.random.random()*2.5
                        if gain>top:top=gain;best=y;pi=i;di=j
                    if best<0:break
                    if top<0 and beta>.4:continue
                    if top<0:break
                    if owner[best]!=36 and owner[best]!=k:cross+=1
                    add(work,mm,best,pi,di);mm+=2;used[best]=1
                    ret=envelope(work,mm,earliest,latest,load)
                polish(work,mm,earliest,latest,load,D)
                out[cnt,0]=mm;out[cnt,1:mm+1]=work[1:mm+1];cnt+=1
    return out[:cnt]


