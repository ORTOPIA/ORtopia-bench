from model import np, T, C, S, lo, hi, M, N
from numba import njit
MAXR=28
def pack(routes):
    G=sum(map(len,routes))
    tr=np.full((G,16),-1,np.int32);L=np.zeros(G,np.int32)
    seq=np.full((M,MAXR),-1,np.int32);size=np.zeros(M,np.int32)
    g=0
    for k,row in enumerate(routes):
        size[k]=len(row)
        for p,trip in enumerate(row):
            seq[k,p]=g;tr[g,:len(trip)]=trip;L[g]=len(trip);g+=1
    return tr,L,seq,size
def unpack(tr,L,seq,size):
    return [[tr[g,:L[g]].tolist()for g in seq[k,:size[k]] if L[g]>0]for k in range(M)]
@njit(cache=True)
def context(tr,L,seq,size,T,C,S,lo,hi):
    G=len(L)
    duration=np.zeros(G);ear=np.zeros((G,16));late=np.zeros_like(ear);fee=np.zeros(G)
    for g in range(G):
        u=N;t=0.
        for i in range(L[g]):
            v=tr[g,i]
            t+=T[u,v];fee[g]+=C[u,v];ear[g,i]=lo[v]-t;late[g,i]=hi[v]-t;t+=S[v];u=v
        duration[g]=t+T[u,N];fee[g]+=C[u,N]
    return L,duration,ear,late,fee
@njit(cache=True)
def segment(row,l,r,t,data):
    L,duration,ear,late,fee=data
    val=0.
    for p in range(l,r):
        j=row[p]
        val+=fee[j]
        for h in range(L[j]):val+=3.*max(0.,ear[j,h]-t,t-late[j,h])
        t+=duration[j]
    return val,t
@njit(cache=True)
def prep(seq,size,data):
    s=np.zeros(seq.shape);c=np.zeros(seq.shape)
    for k in range(M):
        for p in range(size[k]):
            v,t=segment(seq[k],p,p+1,s[k,p],data)
            s[k,p+1]=t;c[k,p+1]=c[k,p]+v
    return s,c
@njit(cache=True)
def make_row(row1,row2,a,b,c,d,n1,n2,swap,out):
    u=0
    for p in range(a):out[u]=row1[p];u+=1
    for p in range(b,d):out[u]=row2[p];u+=1
    if swap:
        for p in range(d,n2):out[u]=row2[p];u+=1
    else:
        for p in range(c,n1):out[u]=row1[p];u+=1
    return u
@njit(cache=True)
def block(seq,size,data,width,seed):
    # Prefix i + block j + suffix i/j, prefix j + block i + suffix j/i.
    # Combined cost computed from both clock shifts. No vehicle-day reset.
    np.random.seed(seed)
    s,c=prep(seq,size,data)
    row=np.empty(MAXR,np.int32);row2=np.empty_like(row)
    gain=0.;steps=0
    for k in np.random.permutation(M):
        for h in np.random.permutation(M):
            if h<=k:continue
            nk=size[k];nh=size[h];best=c[k,nk]+c[h,nh]-1.e-6
            ai=-1;bi=0;aj=0;bj=0;swap=0
            for a in range(nk+1):
                for b in range(nh+1):
                    if abs(s[k,a]-s[h,b])>150.:continue
                    for u in range(a,min(nk,a+width)+1):
                        wi=u-a
                        x,t1=segment(seq[k],a,u,s[h,b],data)
                        for v in range(b,min(nh,b+width)+1):
                            wj=v-b
                            if nk-wi+wj>=MAXR or nh-wj+wi>=MAXR:continue
                            if nk-wi+wj==0 or nh-wj+wi==0:continue
                            y,t2=segment(seq[h],b,v,s[k,a],data)
                            base=c[k,a]+c[h,b]+x+y
                            if wi or wj:
                                p=base+segment(seq[k],u,nk,t2,data)[0]+segment(seq[h],v,nh,t1,data)[0]
                                if p<best:best=p;ai=a;bi=b;aj=u;bj=v;swap=0
                            # Swapping both post-block suffixes duplicates pure suffix exchange
                            # when each prefix takes the other block; evaluate once only.
                            if not wi and not wj and 0<a+nh-v<MAXR and 0<b+nk-u<MAXR:
                                p=base+segment(seq[k],u,nk,t1,data)[0]+segment(seq[h],v,nh,t2,data)[0]
                                if p<best:best=p;ai=a;bi=b;aj=u;bj=v;swap=1
            if ai<0:continue
            gain+=c[k,nk]+c[h,nh]-best;steps+=1
            size[k]=make_row(seq[k],seq[h],ai,bi,aj,bj,nk,nh,swap,row)
            size[h]=make_row(seq[h],seq[k],bi,ai,bj,aj,nh,nk,swap,row2)
            seq[k,:size[k]]=row[:size[k]];seq[h,:size[h]]=row2[:size[h]]
            s,c=prep(seq,size,data)
    return gain,steps
@njit(cache=True)
def three(seq,size,data):
    # Build exact cost of connecting every available depot prefix with every suffix.
    s,c=prep(seq,size,data)
    G=size.sum()+M
    K=np.empty(G,np.int32);pos=K.copy()
    p=0
    for k in range(M):
        for j in range(size[k]+1):
            K[p]=k;pos[p]=j;p+=1
    edge=np.full((G,G),1.e30)
    for i in range(G):
        a=K[i];u=pos[i]
        for j in range(G):
            b=K[j];v=pos[j]
            if a==b or u+size[b]-v<=0 or u+size[b]-v>=MAXR:continue
            edge[i,j]=segment(seq[b],v,size[b],s[a,u],data)[0]-(c[b,size[b]]-c[b,v])
    best=-1.e-7;I=-1;J=0;H=0
    rev=edge.T.copy()
    for i in range(G):
        for j in range(i+1,G):
            if K[j]==K[i]:continue
            dij=edge[i,j]
            for h in range(i+1,G):
                v=dij+edge[j,h]+rev[i,h]
                if v<best:best=v;I=i;J=j;H=h
    if I<0:return 0.
    cp=seq.copy();old=size.copy()
    for i,j in ((I,J),(J,H),(H,I)):
        a=K[i];b=K[j]
        n=old[b]-pos[j]
        seq[a,pos[i]:pos[i]+n]=cp[b,pos[j]:old[b]]
        size[a]=pos[i]+n
    return -best
