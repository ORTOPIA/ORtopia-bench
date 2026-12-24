"""Two-stage production-routing: common setup and routes, scenario-adaptive inventory."""
import numpy as np
from scipy import sparse
from types import SimpleNamespace


def csc_model(env,A,cost,sense,rhs,types,ub=None,maximize=False,qobj=None,lb=None):
 return SimpleNamespace(A=A.tocsr(),c=np.array(cost,dtype=float),op=np.array(sense,dtype='S1'),b=np.array(rhs,dtype=float),typ=np.array(types,dtype='S1'),ub=ub,lb=lb,maximize=maximize,qobj=qobj,ObjCon=0.,Params=SimpleNamespace())


def stages(d,a):
    S,T,n=a['demand'].shape;K=d['fleet'];N=n+1;src,dst=np.nonzero(a['travel']>0);E=len(src)
    z=1+np.arange(K*N).reshape(K,N)
    x=1+K*N+np.arange(K*E).reshape(K,E);rank=x.max()+1+np.arange(K*n).reshape(K,n);B=int(rank.max()+1)
    first=[];senses=[];bounds=[]
    def row(entries,sense,rhs):
        v=np.zeros(B)
        for j,val in entries:v[j]+=val
        first.append(v);senses.append(sense);bounds.append(rhs)
    for i in range(1,N):row([(z[:,i],1)],b'<',1)
    for k in range(K):
        for i in range(N):
            row([(x[k,src==i],1),(z[k,i],-1)],b'=',0)
            row([(x[k,dst==i],1),(z[k,i],-1)],b'=',0)
        for i in range(1,N):row([(z[k,i],1),(z[k,0],-1)],b'<',0)
        for e in np.flatnonzero((src>0)&(dst>0)):
            row([(rank[k,src[e]-1],1),(rank[k,dst[e]-1],-1),(x[k,e],n)],b'<',n-1)
        if k+1<K:
            row([(z[k+1,0],1),(z[k,0],-1)],b'<',0)
            lex=2**np.arange(n-1,-1,-1)
            row([(z[k+1,1:],lex),(z[k,1:],-lex)],b'<',0)
    first=sparse.csr_matrix(first)
    # Recourse coordinates per period: production, all inventories, shortage,
    # and each truck/customer delivery. Linked rows follow inventory balances.
    inv=1+np.arange(N); shortage=1+N+np.arange(n);q=1+N+n+np.arange(K*n).reshape(K,n)
    V=int(q.max()+1);R=N+1+K+K*n
    rec=np.zeros((R,V));prev=np.zeros_like(rec)
    rec[0,0]=1;rec[0,inv[0]]=-1;rec[0,q.ravel()]=-1;prev[0,inv[0]]=1
    for j in range(n):
        rec[j+1,q[:,j]]=1;rec[j+1,shortage[j]]=1;rec[j+1,inv[j+1]]=-1;prev[j+1,inv[j+1]]=1
    rec[N,0]=1
    for k in range(K):rec[N+1+k,q[k]]=1
    rec[N+1+K+np.arange(K*n),q.ravel()]=1
    return dict(S=S,T=T,n=n,K=K,N=N,B=B,V=V,R=R,z=z,x=x,rank=rank,inv=inv,shortage=shortage,q=q,
                src=src,dst=dst,first=first,first_senses=senses,first_rhs=bounds,rec=sparse.csr_matrix(rec),previous=sparse.csr_matrix(prev))


def build(env,d,a):
    dct=stages(d,a);S,T,n,K,N,B,V,R=[dct[k] for k in ('S','T','n','K','N','B','V','R')]
    z,x,rank,inv,short,q=[dct[k] for k in ('z','x','rank','inv','shortage','q')]
    weeks=sparse.eye(T,format='csr')
    first=sparse.kron(weeks,dct['first'],format='csr')
    rec=sparse.kron(weeks,dct['rec'],format='csr')+sparse.kron(sparse.eye(T,k=-1),dct['previous'],format='csr')
    demand=a['demand'];remaining=np.cumsum(demand[:,::-1,:],axis=1)[:,::-1,:]
    M=np.minimum(d['production_capacity'],remaining.sum(axis=2))
    Mp=np.minimum(remaining,np.minimum(a['storage'][1:],d['vehicle_capacity']))
    which=np.r_[0,z[:,0],z[:,1:].ravel()]
    linkvals=np.concatenate((-M[:,:,None],np.full((S,T,K),-d['vehicle_capacity']),-np.tile(Mp,(1,1,K))),axis=2)
    nlink=len(which);row=(np.arange(S*T,dtype='i4')*R+N)[:,None]+np.arange(nlink,dtype='i4')
    col=np.broadcast_to((np.arange(T)*B)[:,None]+which,(S,T,nlink))
    link=sparse.coo_matrix((linkvals.ravel(),(row.ravel(),col.ravel())),shape=(S*T*R,T*B)).tocsr()
    mat=sparse.bmat([[first,None],[link,sparse.kron(sparse.eye(S),rec)]],format='csr')
    rhs=np.zeros((S,T,R));rhs[:,:,1:N]=demand;rhs[:,0,:N]-=a['initial']
    rhs=np.r_[np.tile(dct['first_rhs'],T),rhs.ravel()]
    sense=np.r_[np.tile(dct['first_senses'],T),np.tile(np.r_[np.full(N,b'='),np.full(nlink,b'<')],S*T)]
    cfirst=np.zeros(B);cfirst[0]=d['setup_cost'];cfirst[x]=a['travel'][dct['src'],dct['dst']]
    crec=np.zeros(V);crec[0]=d['production_cost'];crec[inv]=a['holding'];crec[short]=a['penalty']
    c=np.r_[np.tile(cfirst,T),(a['probability'][:,None]*np.tile(crec,T)[None,:]).ravel()]
    firstub=np.ones(B);firstub[rank]=n-1;rectop=np.full((S,T,V),1e100)
    rectop[:,:,inv[0]]=a['storage'][0];rectop[:,:,inv[1:]]=a['storage'][None,None,1:]-demand
    vtype=np.full(B,b'B');vtype[rank]=b'C'
    model=csc_model(env,mat,c,sense,rhs,np.r_[np.tile(vtype,T),np.full(S*T*V,b'C')],ub=np.r_[np.tile(firstub,T),rectop.ravel()])
    model.Params.Method=1
    def reader(raw):
        f=raw[:T*B].reshape(T,B);rec=raw[T*B:].reshape(S,T,V)
        binary=f[:,:rank.min()]
        if np.max(np.abs(binary-np.rint(binary)))>1.1e-5:raise ValueError('Fractional first-stage route or setup')
        return dict(setup=f[:,0]>.5,visit=f[:,z]>.5,arc=f[:,x]>.5,production=rec[:,:,0],
                    inventory=rec[:,:,inv],shortage=rec[:,:,short],delivery=rec[:,:,q])
    return model,None,reader


def verify(d,a,s):
    S,T,n=a['demand'].shape;K=d['fleet'];src,dst=np.nonzero(a['travel']>0);visit=s['visit'];arc=s['arc'];tol=2e-5
    ok=bool(np.all(visit[:,:,1:].sum(axis=1)<=1))
    for t in range(T):
        for k in range(K):
            nodes=np.flatnonzero(visit[t,k]);edges=np.flatnonzero(arc[t,k])
            if not len(nodes) and not len(edges):continue
            if not len(nodes) or nodes[0]!=0 or sorted(src[edges])!=list(nodes) or sorted(dst[edges])!=list(nodes):ok=False;continue
            nxt=dict(zip(src[edges],dst[edges]));current=0;seen=set()
            while current not in seen:seen.add(current);current=nxt[current]
            if current!=0 or seen!=set(nodes):ok=False
        for k in range(K-1):
            ok=ok and tuple(visit[t,k].tolist())>=tuple(visit[t,k+1].tolist())
    demand=a['demand'];I=s['inventory'];q=s['delivery'];p=s['production'];e=s['shortage']
    old=np.concatenate((np.broadcast_to(a['initial'],(S,1,n+1)),I[:,:-1,:]),axis=1)
    remaining=np.cumsum(demand[:,::-1,:],axis=1)[:,::-1,:]
    ok=ok and all(arr.min()>=-tol for arr in (I,q,p,e))
    ok=ok and np.allclose(old[:,:,0]+p,I[:,:,0]+q.sum(axis=(2,3)),atol=tol,rtol=0)
    ok=ok and np.allclose(old[:,:,1:]+q.sum(axis=2)+e,demand+I[:,:,1:],atol=tol,rtol=0)
    ok=ok and np.all(I[:,:,0]<=a['storage'][0]+tol) and np.all(I[:,:,1:]+demand<=a['storage'][1:]+tol)
    ok=ok and np.all(p<=s['setup']*np.minimum(d['production_capacity'],remaining.sum(axis=2))+tol)
    ok=ok and np.all(q.sum(axis=3)<=d['vehicle_capacity']*visit[None,:,:,0]+tol)
    M=np.minimum(remaining,np.minimum(a['storage'][1:],d['vehicle_capacity']))
    ok=ok and np.all(q<=M[:,:,None,:]*visit[None,:,:,1:]+tol)
    fixed=s['setup'].sum()*d['setup_cost']+(arc*a['travel'][src,dst]).sum()
    rec=p*d['production_cost']+I@a['holding']+e@a['penalty']
    return dict(passed=bool(ok),objective=float(fixed+a['probability']@rec.sum(axis=1)),expected_unmet_demand=float(a['probability']@e.sum(axis=(1,2))))
