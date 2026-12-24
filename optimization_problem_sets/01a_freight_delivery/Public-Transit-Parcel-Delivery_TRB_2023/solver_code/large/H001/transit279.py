"""Integral public-transit freight path flows on every admissible line and stop pair."""
import numpy as np
from scipy import sparse
from types import SimpleNamespace


def csc_model(env,A,cost,sense,rhs,types,ub=None,maximize=False,qobj=None,lb=None):
 return SimpleNamespace(A=A.tocsr(),c=np.array(cost,dtype=float),op=np.array(sense,dtype='S1'),b=np.array(rhs,dtype=float),typ=np.array(types,dtype='S1'),ub=ub,lb=lb,maximize=maximize,qobj=qobj,ObjCon=0.,Params=SimpleNamespace())


def paths(d,a):
    B=d['b'];inc,out=a['incoming'],a['outgoing'];L,k=inc.shape
    keys=(inc[:,:,None]*B+out[:,None,:]).ravel()
    sr=np.argsort(keys,kind='stable');sorted_keys=keys[sr]
    line_ids=(sr//(k*k)).astype('i4')
    customers=[];services=[];board=[];alight=[]
    for xs in a['start'].T:
        for ys in a['end'].T:
            requested=xs*B+ys
            left=np.searchsorted(sorted_keys,requested,side='left');num=np.searchsorted(sorted_keys,requested,side='right')-left
            for offset in range(int(num.max())):
                use=np.flatnonzero(num>offset).astype('i4')
                customers.append(use);services.append(line_ids[left[use]+offset]);board.append(xs[use]);alight.append(B+ys[use])
    return tuple(np.concatenate(v) for v in (customers,services,board,alight))


def build(env,d,a):
    orders,lines,start,end=paths(d,a);e=len(orders);n=len(a['demand'])
    B,F=d['b'],d['f'];L=len(a['fleet']);m=2*B+L+F
    rc=np.arange(e,dtype='i4');fd=np.arange(m,dtype='i4')
    R=[orders,n+lines,n+L+start,n+L+end];C=[rc]*4;V=[np.ones(e)]*4
    off=n+L+2*B
    rhs=[a['demand'],np.zeros(L+2*B),np.r_[d['budget'],d['count']]]
    R.extend([n+np.arange(L),n+L+np.arange(2*B),np.full(m,off),np.r_[np.full(2*B,off+1),np.full(L,off+2),np.full(F,off+3)]])
    C.extend([e+2*B+np.arange(L),e+np.arange(2*B),e+fd,e+fd])
    V.extend([-a['linecap'].astype(float),-a['stationcap'].astype(float),a['cost'],np.ones(m)])
    off+=4
    station_rows=(a['incoming'],B+a['outgoing'])
    l=np.arange(L);f=np.arange(F);k=a['incoming'].shape[1]
    def link(lhs,of,child,parent):
        R.extend([off+np.arange(len(lhs)),off+of]);C.extend([e+child,e+parent]);V.extend([np.ones(len(lhs)),-np.ones(len(of))]);rhs.append(np.zeros(len(lhs)))
    link(l,l,2*B+l,2*B+L+a['fleet']);off+=L
    link(np.arange(2*B),np.concatenate([s.ravel() for s in station_rows]),np.arange(2*B),2*B+np.tile(np.repeat(l,k),2));off+=2*B
    for call in station_rows:
        link(l,np.repeat(l,k),2*B+l,call.ravel());off+=L
    link(f,a['fleet'],2*B+L+f,2*B+l);off+=F
    A=sparse.csc_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(off,e+m))
    model=csc_model(env,A,np.r_[np.ones(e),np.zeros(m)],np.full(off,b'<'),np.concatenate(rhs),np.r_[np.full(e,b'I'),np.full(m,b'B')],maximize=True)
    return model,None,lambda x:dict(flow=np.rint(x[:e]).astype('i2'),opened=np.packbits(x[e:]>.5))


def verify(d,a,s):
    order,line,src,dst=paths(d,a);flow=s['flow'];B,F=d['b'],d['f'];L=len(a['fleet']);n=len(a['demand'])
    opened=np.unpackbits(s['opened'],count=2*B+L+F).astype(bool)
    x,y,z=np.split(opened,[2*B,2*B+L])
    st=np.bincount(src,weights=flow,minlength=2*B)+np.bincount(dst,weights=flow,minlength=2*B)
    covered=np.zeros(2*B,bool);covered[a['incoming'][y].ravel()]=True;covered[B+a['outgoing'][y].ravel()]=True
    active=np.bincount(a['fleet'][y],minlength=F)>0
    ok=(flow.min()>=0 and np.all(np.bincount(order,weights=flow,minlength=n)<=a['demand']) and
        np.all(np.bincount(line,weights=flow,minlength=L)<=a['linecap']*y) and np.all(st<=a['stationcap']*x)
        and np.all(~x|covered) and np.all(~y|(z[a['fleet']]&x[a['incoming']].any(axis=1)&x[B+a['outgoing']].any(axis=1))) and
        np.all(~z|active) and np.all(np.array([sum(x),sum(y),sum(z)])<=d['count']) and a['cost']@opened<=d['budget']+1e-6)
    return dict(passed=bool(ok),objective=float(flow.sum()))
