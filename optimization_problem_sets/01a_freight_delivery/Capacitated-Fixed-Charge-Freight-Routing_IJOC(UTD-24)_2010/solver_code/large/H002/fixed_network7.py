"""Original unsplittable path FCNF over every path of a generated layered DAG."""
import numpy as np
from scipy import sparse
from core import csc_model
def routeids(d,a):
    b,ns,nt=d['hubs_per_layer'],d['sources'],d['destinations'];o=a['origin'];t=a['destination'];n=len(o)
    v=np.arange(b);p=np.repeat(v,b);q=np.tile(v,b)
    l1=o[:,None]*b+p;l2=np.broadcast_to(ns*b+p*b+q,l1.shape);l3=ns*b+b*b+q*nt+t[:,None]
    direct=ns*b+b*b+b*nt+o*nt+t
    return l1,l2,l3,direct
def structure(d,a):
    i,j,k,direct=routeids(d,a);c=a['unit_cost'];cost=c[i]+c[j]+c[k];groups=a['origin']*d['destinations']+a['destination']
    return dict(all_direct_and_two_layer_paths=cost.shape[1]>=4,nonconstant_route_cost=bool(np.all(np.ptp(cost,axis=1)>0)),
                alternatives_to_all_hubs=bool(np.all(a['capacity'][direct]>=a['demand'])),positive_opening_tradeoffs=bool(np.all(a['fixed_cost']>0)),distinct_od=len(np.unique(groups))==len(groups))
def build(env,d,a):
    l1,l2,l3,direct=routeids(d,a);n,h=l1.shape;paths=h+1;m=len(a['capacity']);e=n*paths
    idx=np.arange(e,dtype='i4').reshape(n,paths);yy=e+np.arange(m,dtype='i4');demand=a['demand']
    R=[np.repeat(np.arange(n,dtype='i4'),paths)];C=[idx.ravel()];V=[np.ones(e)]
    # Article (10), one row per actual commodity/arc, aggregating all paths using it.
    b=d['hubs_per_layer'];base=n+m;off=0
    for leg,key,width,uni in [(l1,np.repeat(np.arange(b),b),b,l1[:,::b]),(l2,np.arange(h),h,l2),
                              (l3,np.tile(np.arange(b),b),b,l3[:,:b]),(direct[:,None],np.array([0]),1,direct[:,None])]:
        cols=idx[:,-1:] if width==1 else idx[:,:h]
        dyn=base+off+np.arange(n)[:,None]*width+key
        slots=(base+off+np.arange(n*width,dtype='i4')).ravel()
        R.extend([n+leg.ravel(),dyn.ravel(),slots]);C.extend([cols.ravel(),cols.ravel(),(e+uni).ravel()])
        V.extend([np.repeat(demand,cols.shape[1]).astype(float),np.ones(cols.size),-np.ones(uni.size)]);off+=n*width
    R.append(n+np.arange(m));C.append(yy);V.append(-a['capacity'].astype(float))
    A=sparse.csc_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(base+off,e+m))
    unit=a['unit_cost'];route_cost=np.c_[unit[l1]+unit[l2]+unit[l3],unit[direct]]
    model=csc_model(env,A,np.r_[(route_cost*demand[:,None]).ravel(),a['fixed_cost']],np.r_[np.full(n,b'='),np.full(m+off,b'<')],np.r_[np.ones(n),np.zeros(m+off)],np.full(e+m,b'B'))
    model.Params.Method=1
    model.Params.NodeMethod=1
    def read(x):
        flags=(x[:e].reshape(n,paths)>.5)
        if not np.all(flags.sum(axis=1)==1):raise ValueError('Invalid route assignment')
        return dict(route=flags.argmax(axis=1).astype('i2'),opened=np.packbits(x[e:]>.5))
    return model,None,read
def verify(d,a,s):
    l1,l2,l3,direct=routeids(d,a);n,h=l1.shape;choice=s['route'];open_=np.unpackbits(s['opened'],count=len(a['capacity'])).astype(bool)
    isvia=choice<h;r=np.flatnonzero(isvia);idx=choice[r];weights=a['demand'];arcs=[l[r,idx] for l in (l1,l2,l3)]+[direct[~isvia]]
    loads=sum(np.bincount(v,weights=(weights[r] if j<3 else weights[~isvia]),minlength=len(open_)) for j,v in enumerate(arcs))
    return dict(passed=bool(np.all((choice>=0)&(choice<=h)) and np.all(loads<=open_*a['capacity']+1e-6)),
                objective=float(loads@a['unit_cost']+open_@a['fixed_cost']))
