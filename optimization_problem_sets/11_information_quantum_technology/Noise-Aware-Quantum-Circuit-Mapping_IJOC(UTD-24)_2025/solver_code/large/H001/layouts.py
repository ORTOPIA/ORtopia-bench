"""Common support enumeration and conditional Hungarian layer placement."""
from base161 import *
from numba import njit
def matchings(holes):
    left=sorted(set(U)-set(holes))
    right=sorted(set(V)-set(holes))
    order=sorted(range(15),key=lambda i:(D[left[i],right]==1).sum())
    M=[];r=np.zeros(15,np.int64)
    def visit(i,usable):
        if i==15:
            M.append(r.copy());return
        j=order[i]
        for y in usable:
            if D[left[j],y]==1:
                r[j]=y
                visit(i+1,usable-{y})
    visit(0,set(right))
    if not M:return np.empty((0,15,2),np.int64)
    b,C=costs(holes)
    mats=np.stack([np.broadcast_to(left,(len(M),15)),np.array(M)],axis=-1)
    f=np.minimum(C,C.T)[mats[:,:,0],mats[:,:,1]].sum(axis=1)
    return mats[np.argsort(f)]
@njit
def solve_lsa(T,cost,pot,assignment):
    # Exact dense Hungarian solve on a 15 x 15 reduced slot matrix.
    n=15
    u=np.zeros(16);v=np.zeros(16);p=np.zeros(16,np.int64)
    label=np.empty(16);visit=np.empty(16,np.bool_);way=np.empty(16,np.int64)
    for i in range(1,16):
        p[0]=i;j=0;visit[:]=False;label[:]=1e20
        while p[j]:
            visit[j]=True;g=p[j]
            best=1e30;at=0
            for k in range(1,16):
                if visit[k]:continue
                val=cost[g-1,T[k-1,0],T[k-1,1]]-u[g]-v[k]
                if val<label[k]:label[k]=val;way[k]=j
                if label[k]<best:best=label[k];at=k
            for k in range(16):
                if visit[k]:u[p[k]]+=best;v[k]-=best
                else:label[k]-=best
            j=at
        while j:
            k=way[j]
            p[j]=p[k];j=k
    for j in range(15):assignment[p[j+1]-1]=j
    for h in range(15):pot[h]=u[h+1]
    return -v[0]
@njit
def template_list(w,G,M):
    out=np.empty((80,15,2),np.int64)
    v=np.empty(36,np.int64)
    for t in range(80):
        for g in range(15):
            i=w[t,G[t,g,0]];j=w[t,G[t,g,1]];v[i]=j;v[j]=i
        for k in range(15):
            u=M[0,k,0];out[t,k,0]=u;out[t,k,1]=v[u]
    return out
@njit
def data_slot(G,C,QD,edges,cost,flip):
    for g in range(15):
        p=G[g,0];q=G[g,1]
        for h in range(len(edges)):
            x,y=edges[h,0],edges[h,1]
            a=C[x,y]+QD[p,x]+QD[q,y]
            b=C[y,x]+QD[p,y]+QD[q,x]
            cost[g,x,y]=min(a,b);flip[g,x,y]=a>b
@njit
def read_slot(G,T,flip,ass,wnew):
    for g in range(15):
        p,q=G[g,0],G[g,1];j=ass[g];x,y=T[j,0],T[j,1]
        if flip[g,x,y]:x,y=y,x
        wnew[p]=x;wnew[q]=y
@njit
def layer_cost(G,w,C):
    z=0.
    for g in range(15):z+=C[w[G[g,0]],w[G[g,1]]]
    return z
@njit
def mv(a,b,D):
    v=0.
    for i in range(30):v+=D[a[i],b[i]]
    return v
@njit
def exact_response(w,G,D,C,M,edges,rounds,first,last):
    cost=np.empty((15,36,36));flip=np.empty((15,36,36),np.bool_)
    QD=np.zeros((30,36))
    ass=np.empty(15,np.int64);pot=np.empty(15)
    for sweep in range(rounds):
        gain=0.
        for ix in range(first,last):
            t=ix if sweep%2==0 else last-1-(ix-first)
            QD[:]=0
            val=layer_cost(G[t],w[t],C)
            for dt in (-1,1):
                h=t+dt
                if not 0<=h<80:continue
                val+=mv(w[t],w[h],D)
                for q in range(30):
                    for s in range(36):QD[q,s]+=D[w[h,q],s]
            data_slot(G[t],C,QD,edges,cost,flip)
            best=val
            for Mx in M:
                z=solve_lsa(Mx,cost,pot,ass)
                if z<best-1.e-9:
                    best=z
                    read_slot(G[t],Mx,flip,ass,w[t])
            gain+=val-best
        if gain<1.e-8:break
@njit
def lift(w,G,D,C,M,edges,alpha,noise):
    cost=np.empty((15,36,36));flip=np.empty((15,36,36),np.bool_)
    QD=np.zeros((30,36));y=np.empty_like(w)
    ass=np.empty(15,np.int64);pot=np.empty(15)
    for t in range(80):
        for q in range(30):
            for s in range(36):
                near=(D[w[t-1,q],s] if t else 0.)+(D[w[t+1,q],s] if t<79 else 0.)
                QD[q,s]=alpha*D[w[t,q],s]+(1.-alpha*.5)*near+noise*np.random.random()
        data_slot(G[t],C,QD,edges,cost,flip)
        best=1.e50
        for Mx in M:
            z=solve_lsa(Mx,cost,pot,ass)
            if z<best-1.e-10:
                best=z;read_slot(G[t],Mx,flip,ass,y[t])
    return y
def edge_pool(M):
    return np.unique(M.reshape(-1,2),axis=0)

