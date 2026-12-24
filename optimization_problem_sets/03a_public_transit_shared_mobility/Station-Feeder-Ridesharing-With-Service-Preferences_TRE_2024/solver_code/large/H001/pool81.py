"""Arc-based first-mile pooling with group ride-time and co-rider preferences."""
import numpy as np
from scipy import sparse
from types import SimpleNamespace


def csc_model(env,A,cost,sense,rhs,types,ub=None,maximize=False,qobj=None,lb=None):
 return SimpleNamespace(A=A.tocsr(),c=np.array(cost,dtype=float),op=np.array(sense,dtype='S1'),b=np.array(rhs,dtype=float),typ=np.array(types,dtype='S1'),ub=ub,lb=lb,maximize=maximize,qobj=qobj,ObjCon=0.,Params=SimpleNamespace())


def geometry(a):
    p=a['points'];return (np.linalg.norm(a['garage'][:,None,:]-p,axis=2),
                          np.linalg.norm(p[:,None,:]-p,axis=2),np.linalg.norm(p-a['station'],axis=1))


def layout(a):
    n=len(a['party']);k=len(a['seats']);ready,between,final=geometry(a)
    # Remove only arcs whose pickup or station deadline fails even when used alone.
    u,v=np.nonzero((~np.eye(n,dtype=bool))&
                   (a['earliest'][:,None]+a['service'][:,None]+between<=a['deadline'][None,:]-final-a['service'][None,:]))
    src=np.r_[np.full(n,-1),u,np.arange(n)];dst=np.r_[np.arange(n),v,np.full(n,n)]
    e=len(src);X=np.arange(k*e,dtype='i4').reshape(k,e);end=X.size
    lens=(k*n,k,k,k*n,k,n,n);bounds=np.cumsum((end,*lens));ids=[np.arange(lo,hi,dtype='i4') for lo,hi in zip(bounds,bounds[1:])]
    assign,y,load,pick,arrival,z,c=ids
    distance=np.c_[ready,np.broadcast_to(between[u,v],(k,len(u))),np.broadcast_to(final,(k,n))]
    return src,dst,X,assign.reshape(k,n),y,load,pick.reshape(k,n),arrival,z,c,distance


def build(env,d,a):
    i,j,x,b,y,load,t,t0,z,c,dist=layout(a);k,n=b.shape;nv=int(c[-1])+1;P=a['party'].sum();T=a['deadline'].max()
    pieces=[];sense=[];rhs=[]
    def block(shape,kind,bnd,terms):
        rows=[];cols=[];values=[];size=int(np.prod(shape))
        for r,idx,coef in terms:
            rr,cc,v=np.broadcast_arrays(r,idx,coef);rows.append(rr.ravel());cols.append(cc.ravel());values.append(v.ravel())
        pieces.append(sparse.coo_matrix((np.concatenate(values),(np.concatenate(rows),np.concatenate(cols))),shape=(size,nv)).tocsr())
        sense.append(np.full(size,kind));rhs.append(np.broadcast_to(bnd,shape).ravel())
    seq=np.arange(n,dtype='i4');cars=np.arange(k,dtype='i4');kn=np.arange(k*n,dtype='i4').reshape(k,n)
    dep=np.flatnonzero(i<0);ret=np.flatnonzero(j==n);arc=np.flatnonzero((i>=0)&(j<n))
    block((n,),b'=',1,[(seq,b,1)])
    for active,vertex in ((np.flatnonzero(i>=0),i),(np.flatnonzero(j<n),j)):
        block((k,n),b'=',0,[(kn[:,vertex[active]],x[:,active],1),(kn,b,-1)])
    for active in (dep,ret):
        block((k,),b'=',0,[(cars[:,None],x[:,active],1),(cars,y,-1)])
    block((k,),b'=',0,[(cars[:,None],b,a['party']),(cars,load,-1)])
    block((k,n),b'<',P+a['party']+a['coriders'],[(kn,b,P),(kn,load[:,None],1),(kn,c,-1)])
    r=np.arange(k*len(arc),dtype='i4').reshape(k,-1)
    block(r.shape,b'<',T-dist[:,arc]-a['service'][i[arc]],[(r,t[:,i[arc]],1),(r,t[:,j[arc]],-1),(r,x[:,arc],T)])
    block((k,n),b'<',T-dist[:,ret]-a['service'],[(kn,t,1),(kn,t0[:,None],-1),(kn,x[:,ret],T)])
    block((k,n),b'<',T-a['ready'][:,None]-dist[:,dep],[(kn,t,-1),(kn,x[:,dep],T)])
    block((k,n),b'<',T+a['deadline'],[(kn,t0[:,None],1),(kn,b,T)])
    block((k,n),b'<',T+a['comfort'],[(kn,t0[:,None],1),(kn,t,-1),(kn,b,T),(kn,z,-1)])
    lb=np.zeros(nv);ub=np.full(nv,np.inf);ub[b]=ub[x]=ub[y]=1;ub[load]=a['seats']
    lb[t]=a['earliest'];ub[t]=a['deadline']-dist[:,ret]-a['service'];ub[t0]=a['close']
    obj=np.zeros(nv);obj[x]=d['distance_cost']*dist;obj[y]=d['fixed'];priority=a['high'].astype(int)
    obj[z]=a['party']*np.array(d['ride_rates'])[priority];obj[c]=a['party']*np.array(d['crowd_rates'])[priority]
    types=np.full(nv,b'C');types[x]=types[y]=b'B';types[c]=b'I'
    model=csc_model(env,sparse.vstack(pieces),obj,np.concatenate(sense),np.concatenate(rhs),types,lb=lb,ub=ub)
    model.Params.Method=1;model.Params.NodeMethod=1
    def read(raw):
        car,edge=np.nonzero(raw[x]>.5)
        return dict(car=car.astype('i4'),head=i[edge],tail=j[edge],pickup=raw[t],arrival=raw[t0],ride=raw[z],crowd=raw[c])
    return model,None,read


def verify(d,a,s):
    n=len(a['party']);seen=set();val=0.;tol=2e-5
    ok=bool(np.all(np.isfinite(s['pickup'])) and np.all(np.isfinite(s['arrival'])) and
            np.all(s['ride']>=-tol) and np.all(s['crowd']>=-tol) and np.allclose(s['crowd'],np.rint(s['crowd']),rtol=0,atol=tol))
    for k in range(len(a['seats'])):
        on=s['car']==k
        if not np.any(on):continue
        succ=dict(zip(s['head'][on],s['tail'][on]));u=-1;seq=[];clock=a['ready'][k];pos=a['garage'][k];km=0.
        while u in succ:
            u=succ.pop(u);dest=a['station'] if u==n else a['points'][u]
            leg=float(np.linalg.norm(dest-pos));pos=dest;km+=leg
            if u==n:
                ok=ok and clock+leg<=s['arrival'][k]+tol;break
            if u in seen:ok=False;break
            seen.add(u);seq.append(u);tm=s['pickup'][k,u]
            ok=ok and max(clock+leg,a['earliest'][u])<=tm+tol
            clock=tm+a['service'][u]
        if succ or u!=n or not seq:ok=False;break
        guests=a['party'][seq];total=guests.sum();arr=s['arrival'][k]
        ok=ok and total<=a['seats'][k] and arr<=min(min(a['deadline'][seq]),a['close'][k])+tol
        ok=ok and np.all(arr-s['pickup'][k,seq]-a['comfort'][seq]<=s['ride'][seq]+tol)
        ok=ok and np.all(total-guests-a['coriders'][seq]<=s['crowd'][seq]+tol)
        val+=km*d['distance_cost']+d['fixed']
    hi=a['high'].astype(int)
    val+=a['party']@(s['ride']*np.array(d['ride_rates'])[hi]+s['crowd']*np.array(d['crowd_rates'])[hi])
    return dict(passed=bool(ok and len(seen)==n),objective=float(val))
