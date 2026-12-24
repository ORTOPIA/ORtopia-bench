"""Simultaneous cut selection, reassignment and exact resource propagation.
Vertices correspond to a particular cut of one incumbent path. A selected edge
uses the prefix of its tail and the suffix of its head. One cut per active vehicle
and conservation at every cut enforce simultaneous, cyclic recombination.
"""
from improve161 import *
from portfolio161 import evaluate,incidence
from master161 import _Highs,setting,HighsStatus
from scipy.sparse import coo_matrix,vstack
from scipy.sparse.csgraph import connected_components
@njit(cache=True)
def prepare(init,D,price,owner,who,pivot,V,seed):
    np.random.seed(seed)
    vertices=len(who)*V
    pre=np.zeros((vertices,40),dtype=np.int16);post=pre.copy()
    removed=np.zeros((vertices,n),dtype=np.uint8)
    allowed=np.zeros(n,dtype=np.uint8)
    for x in range(n):
        if owner[x]==36:allowed[x]=1
    early=np.empty(W);late=np.empty(W);load=np.empty(W,dtype=np.int64)
    T=np.zeros((vertices,2))
    for k in range(len(who)):
        r=who[k];m=int(init[r,0]);seq=np.full(W,N,dtype=np.int64)
        seq[1:m+1]=init[r,1:m+1]
        envelope(seq,m,early,late,load)
        start=np.zeros(n,dtype=np.int64);end=np.zeros(n,dtype=np.int64)
        for i in range(1,m+1):
            x=seq[i]
            if x<n:start[x]=i
            else:end[x-n]=i
        for j in range(V):
            h=k*V+j
            # Baseline vertices split on an empty vehicle and drop nothing.
            # Other cuts drop all orders spanning the boundary, and occasionally
            # an additional nearby request. Reassignment is decided in the master.
            t=pivot+(np.random.random()-.5)*(0. if j<2 else 26.)
            p=-1;best=1e10
            for i in range(m+1):
                if j==0 and load[i]>0:continue
                cost=abs(early[i]-t)
                if j>1:cost+=np.random.random()*3.
                if cost<best:best=cost;p=i
            for i in range(1,p+1):
                x=seq[i]
                if x<n and end[x]>p:removed[h,x]=1
            if j>=2:
                for turn in range(1+int(j>=4)):
                    win=-1.e5;dropid=-1
                    for i in range(max(1,p-5),min(m+1,p+6)):
                        x=seq[i]%n
                        if removed[h,x]:continue
                        rank=np.random.random()*9.-abs(i-p)*1.2-.18*price[x]
                        if rank>win:win=rank;dropid=x
                    if dropid>=0:removed[h,dropid]=1
            for i in range(1,m+1):
                x=seq[i]
                if removed[h,x%n]:
                    allowed[x%n]=1;continue
                if i<=p:
                    pre[h,0]+=1;pre[h,pre[h,0]]=x
                else:
                    post[h,0]+=1;post[h,post[h,0]]=x
            a=0.;u=N
            for i in range(1,pre[h,0]+1):
                x=pre[h,i];a=serve(x,a+D[u,x]);u=x
            T[h,0]=a
            b=meter[-1];u=N
            for i in range(post[h,0],0,-1):
                x=post[h,i];b-=D[x,u];z=zone(b);h0=b-s[x]*speed[z]
                if h0<meter[z] and z>0:h0=meter[z]+(h0-meter[z])*speed[z-1]/speed[z]
                b=min(hi[x],h0);u=x
            T[h,1]=b
    return pre,post,removed,T,np.where(allowed>0)[0]
@njit(cache=True)
def arc_pool(pre,post,removed,T,ids,owner,price,D,V,variants,seed):
    np.random.seed(seed)
    vertices=len(pre)
    full=np.zeros((vertices*vertices*(1+variants),40),dtype=np.int16)
    p=np.empty(len(full),dtype=np.int64);q0=p.copy()
    warm=np.full(vertices//V,-1,dtype=np.int64)
    early=np.empty(W);late=np.empty(W);load=np.empty(W,dtype=np.int64)
    count=0
    for u in range(vertices):
        a=int(pre[u,0]);last=pre[u,a] if a>0 else N
        for v in range(vertices):
            if u!=v and u//V==v//V:continue
            b=int(post[v,0]);first=post[v,1] if b else N
            if T[u,0]+D[last,first]>T[v,1]+1e-8:continue
            length=a+b
            if length<2 or length>38:continue
            seq=np.full(W,N,dtype=np.int64)
            seq[1:a+1]=pre[u,1:a+1];seq[a+1:length+1]=post[v,1:b+1]
            # Original arcs are kept as a discrete warm start even when no
            # alternative choices would be attractive at the selected pivot.
            if u==v and u%V==0:warm[u//V]=count
            else:polish(seq,length,early,late,load,D)
            full[count,0]=length;full[count,1:length+1]=seq[1:length+1]
            p[count]=u;q0[count]=v;initial=count;count+=1
            for mode in range(variants):
                mm=length;work=seq.copy()
                used=np.zeros(n,dtype=np.uint8)
                for i in range(1,mm+1):
                    x=work[i]
                    if x<n:used[x]=1
                ret=envelope(work,mm,early,late,load)
                for fill in range(5):
                    if mm>36:break
                    chosen=-1;best=0.;pi=-1;di=-1
                    beta=.36 if fill>1 else .36+np.random.random()*(.85 if mode else .15)
                    for x in ids:
                        if used[x]:continue
                        local=removed[u,x] or removed[v,x]
                        if mode==0 and not local and owner[x]<36:continue
                        t,i,j=insert(work,mm,early,late,load,x,D)
                        if i<0:continue
                        d=profit[x]-beta*(t-ret)
                        if mode!=0:d-=price[x]*(.62+np.random.random()*.42)
                        if local and mode==0:d+=2.
                        if mode>=2:d+=np.random.random()*4
                        if d>best:best=d;chosen=x;pi=i;di=j
                    if chosen<0:break
                    add(work,mm,chosen,pi,di);mm+=2;used[chosen]=1
                    ret=envelope(work,mm,early,late,load)
                if mm==length:continue
                polish(work,mm,early,late,load,D)
                duplicate=False
                for cmp in range(initial+1,count):
                    if full[cmp,0]!=mm:continue
                    ok=True
                    for i in range(1,mm+1):
                        if full[cmp,i]!=work[i]:ok=False;break
                    if ok:duplicate=True;break
                if duplicate:continue
                full[count,0]=mm;full[count,1:mm+1]=work[1:mm+1]
                p[count]=u;q0[count]=v;count+=1
    assert np.all(warm>=0)
    return full[:count].copy(),p[:count].copy(),q0[:count].copy(),warm
def binary(A,lower,upper,gain,warm,bt,seed):
    M,L=A.shape
    h=_Highs()
    for k,v in [('output_flag',False),('threads',1),('parallel','off'),('time_limit',float(bt)),
                ('mip_rel_gap',.00001),('random_seed',int(seed))]:setting(h,k,v)
    status=h.addRows(M,lower,upper,0,np.zeros(M+1,np.int32),np.empty(0,np.int32),np.empty(0,float))
    assert status==HighsStatus.kOk
    assert h.addCols(L,-gain,np.zeros(L),np.ones(L),A.nnz,A.indptr,A.indices,A.data)==HighsStatus.kOk
    cols=np.arange(L,dtype=np.int32)
    assert h.changeColsIntegrality(L,cols,np.ones(L,dtype=np.uint8))==HighsStatus.kOk
    w=np.zeros(L);w[warm]=1.
    assert h.setSolution(L,cols,w)==HighsStatus.kOk
    h.run()
    answer=h.getSolution()
    if not answer.value_valid:return warm
    chosen=np.flatnonzero(np.asarray(answer.col_value)>.5)
    if len(chosen)!=len(warm) or gain[chosen].sum()<=1e-7:return warm
    check=np.asarray(A[:,chosen].sum(axis=1)).ravel()
    assert (check>=lower-1e-7).all() and (check<=upper+1e-7).all()
    return chosen
def cycle(init,price,owner,who,pivot,V,variants,bt,seed):
    Acount=len(who)
    pre,post,removed,times,ids=prepare(init,D,price,owner,who,pivot,V,seed)
    arcs,tail,head,warm=arc_pool(pre,post,removed,times,ids,owner,price,D,V,variants,seed+1)
    R=len(pre);L=len(arcs)
    col=np.arange(L);ones=np.ones(L)
    con=coo_matrix((ones,(tail//V,col)),shape=(Acount,L)).tocsc()
    F=coo_matrix((np.r_[ones,-ones],(np.r_[tail,head],np.r_[col,col])),shape=(R,L)).tocsc()
    # The summed suffix incidence terms cancel by cut conservation.
    # Subtracting a baseline column and cancelling the suffix lowers the
    # density of both the customer matrix and the objective coefficients.
    old=incidence(init[who]);suffix=incidence(post)
    B=incidence(arcs)-old[:,tail//V]+suffix[:,tail]-suffix[:,head]
    base=evaluate(init[who],D);newvalue=evaluate(arcs,D)
    sufvalue=suffix.T@profit
    gain=newvalue-base[tail//V]+sufvalue[tail]-sufvalue[head]
    A=vstack((con,F,B),format='csc');A.eliminate_zeros()
    low=np.r_[np.ones(Acount),np.zeros(R),np.full(n,-np.inf)]
    high=np.r_[np.ones(Acount),np.zeros(R),(owner==36).astype(float)]
    assert np.abs(gain[warm]).max()<1.e-6
    chosen=binary(A,low,high,gain,warm,bt,seed)
    trial=init.copy()
    trial[who[tail[chosen]//V]]=arcs[chosen]
    assert np.max(incidence(trial).sum(axis=1))<=1
    value=evaluate(trial,D).sum()
    assert abs(value-evaluate(init,D).sum()-gain[chosen].sum())<1.e-5
    stats=(L,int((tail[chosen]!=head[chosen]).sum()),float(gain[chosen].sum()))
    return trial,arcs,stats

