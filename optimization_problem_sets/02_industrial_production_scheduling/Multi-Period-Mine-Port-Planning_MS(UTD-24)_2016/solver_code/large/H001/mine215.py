"""Mine schedule selection coupled to port throughput and product blending."""
import numpy as np
from scipy import sparse
from types import SimpleNamespace


def csc_model(env,A,cost,sense,rhs,types,ub=None,maximize=False,qobj=None,lb=None):
 return SimpleNamespace(A=A.tocsr(),c=np.array(cost,dtype=float),op=np.array(sense,dtype='S1'),b=np.array(rhs,dtype=float),typ=np.array(types,dtype='S1'),ub=ub,lb=lb,maximize=maximize,qobj=qobj,ObjCon=0.,Params=SimpleNamespace())


def routes(a):
    M,J,L,T=a['tons'].shape;B=len(a['port']);lots=np.arange(M*J*L*T,dtype='i4')
    product=[];shipment=[];order=[];period=lots%T
    for delay in (0,1):
        active=lots[period+delay<T]
        for b in range(B):
            order.append(active);product.append(np.full(len(active),b,dtype='i4'));shipment.append(active%T+delay)
    return np.concatenate(order),np.concatenate(product),np.concatenate(shipment)


def build(env,d,a):
    tons=a['tons'];M,J,L,T=tons.shape;B=len(a['port']);Q=len(a['penalty']);P=len(a['cap'])
    lot,b,t=routes(a);E=len(lot);lots=tons.size;g=lot//T%L;mp=M*J
    balance=M+np.arange(lots,dtype='i4');port0=M+lots;blend0=port0+P*T
    product=(b*L+g)*T+t;K=B*L*T*Q;group=product*Q
    # Each column is one physical shipment, coupling its originating tonnage
    # to port capacity and all upper/lower concentration limits.
    width=2+2*Q;ptr=np.arange(E+1,dtype='i4')*width
    rr=np.empty((E,width),dtype='i4');vv=np.empty((E,width))
    rr[:,0]=balance[lot];rr[:,1]=port0+a['port'][b]*T+t;vv[:,:2]=1
    grade=a['assay'].reshape(lots,Q);lower=a['lo'].reshape(-1,Q);upper=a['hi'].reshape(-1,Q)
    for qi in range(Q):
        rr[:,2+2*qi]=blend0+group+qi;rr[:,3+2*qi]=blend0+K+group+qi
        vv[:,2+2*qi]=grade[lot,qi]-upper[product,qi]
        vv[:,3+2*qi]=lower[product,qi]-grade[lot,qi]
    nr=blend0+2*K
    flow=sparse.csc_matrix((vv.ravel(),rr.ravel(),ptr),shape=(nr,E))
    selected=sparse.coo_matrix((np.r_[np.ones(mp),-tons.ravel()],
              (np.r_[np.repeat(np.arange(M),J),balance],np.r_[np.arange(mp),np.repeat(np.arange(mp),L*T)])),shape=(nr,mp))
    slack=sparse.coo_matrix((-np.ones(2*K),(blend0+np.arange(2*K),np.arange(2*K))),shape=(nr,2*K))
    mat=sparse.hstack((selected,flow,slack),format='csc')
    c=np.r_[-T*d['weight_value']*a['value'].ravel(),np.zeros(E),np.tile(a['penalty'],2*B*L*T)]
    model=csc_model(env,mat,c,np.r_[np.full(port0,b'='),np.full(nr-port0,b'<')],np.r_[np.ones(M),np.zeros(lots),a['cap'].ravel(),np.zeros(2*K)],
                    np.r_[np.full(mp,b'B'),np.full(E+2*K,b'C')]);model.Params.Method=1
    def read(raw):
        x=raw[:mp].reshape(M,J)
        if np.max(np.abs(x-np.rint(x)))>1.1e-5 or not np.all((x>.5).sum(axis=1)==1):raise ValueError('Invalid mine plan')
        return dict(plan=x.argmax(axis=1).astype('i2'),tons_shipped=raw[mp:mp+E],deviation=raw[mp+E:].reshape(2,B,L,T,Q))
    return model,None,read


def verify(d,a,s):
    v=a['tons'];M,J,L,T=v.shape;lot,b,t=routes(a);w=s['tons_shipped'];p=s['plan'];dev=s['deviation'];B=len(a['port']);Q=len(a['penalty'])
    if np.any((p<0)|(p>=J)) or np.any(w<-1e-5):return dict(passed=False,objective=0.)
    mass=np.bincount(lot,weights=w,minlength=v.size).reshape(v.shape)
    expect=v*(np.arange(J)[None,:,None,None]==p[:,None,None,None])
    business=(b*L+lot//T%L)*T+t
    delivered=np.bincount(business,weights=w,minlength=B*L*T).reshape(B,L,T)
    ports=np.zeros_like(a['cap']);np.add.at(ports,a['port'],delivered.sum(axis=1))
    assays=a['assay'].reshape(-1,Q)
    blend=np.stack([np.bincount(business,weights=w*assays[lot,qi],minlength=B*L*T).reshape(B,L,T) for qi in range(Q)],axis=-1)
    penalties=np.maximum(0,np.stack((blend-delivered[...,None]*a['hi'],delivered[...,None]*a['lo']-blend)))
    ok=np.max(np.abs(mass-expect))<=2e-5 and np.all(ports<=a['cap']+2e-5) and np.all(dev>=penalties-2e-5)
    base=T*d['weight_value']*a['value'][np.arange(M),p].sum()
    return dict(passed=bool(ok),objective=float((dev@a['penalty']).sum()-base),physical_cost=float((penalties@a['penalty']).sum()-base))
