"""P0279 registered large-instance feasibility checks."""

import numpy as np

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
