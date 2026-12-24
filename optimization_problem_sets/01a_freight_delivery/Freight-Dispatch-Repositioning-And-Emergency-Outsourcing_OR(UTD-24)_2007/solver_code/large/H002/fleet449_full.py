"""H002: two distinct truck fleets compete for the same observed consignments."""
import hashlib
from pathlib import Path
import numpy as np
from scipy import sparse

from core import csc_model
import freight449

ORIGINAL_SHA='eb71425780989d610470794ea2393f757b547d4b15b0e039dd668e810ccf0eb2'


def extend(original,a,rng):
    n,k=original['locations'],original['load_types']
    # Production has enough trucks for both types at every origin. Small
    # validation fixtures with a single truck gain a second type for coverage.
    total=np.maximum(a['supply'],2)
    share=rng.uniform(.25,.75,n)
    rigid=np.clip(np.rint(share*total).astype('i4'),1,total-1)
    supply=np.stack([rigid,total-rigid])
    xy=a['coordinates'];dist=np.linalg.norm(xy[:,None,:]-xy[None,:,:],axis=2)
    commodity=np.linspace(-1.,1.,k)
    # Rigid trucks handle lighter/more urban freight economically. Tractor
    # units have a line-haul advantage and different loading costs. Diverse
    # lane-specific quotations remain after these operating differences.
    difference=(1150*commodity[None,None,:]+820*(dist[:,:,None]-.52)
                +rng.normal(0,230,(n,n,k)))
    gap=np.rint(difference).astype('i4');gap[gap==0]=1
    loaded=np.stack([a['loaded_cost']+gap,a['loaded_cost']-gap])
    loaded[loaded==0]=1
    collided=loaded[0]==loaded[1]
    loaded[1,collided]+=1
    empty=np.stack([np.rint(a['empty_cost']*.96+520*dist),np.rint(a['empty_cost']*1.18+60*dist)]).astype('i4')
    empty[:,np.arange(n),np.arange(n)]=0
    count=min(len(a['width']),int(supply.sum(axis=1).min()))
    # Every segment has positive capacity; all curves cover the physically
    # possible post-decision fleet for that type, including its last segment.
    fractions=np.cumsum(a['width'].astype(float))/a['width'].sum()
    fractions=fractions[np.rint(np.linspace(0,len(fractions)-1,count)).astype(int)]
    widths=[]
    for fleet in supply.sum(axis=1):
        extra=fleet-count
        edges=np.r_[0,np.arange(1,count+1)+np.rint(fractions*extra).astype('i4')]
        widths.append(np.diff(edges))
    prior=a['slope'][:,np.rint(np.linspace(0,a['slope'].shape[1]-1,count)).astype(int)]
    slopes=[]
    for kind in range(2):
        premium=rng.integers(-900,901,(n,1))
        slope=prior+premium+np.cumsum(rng.integers(5,100,(n,count)),axis=1)
        slopes.append(slope)
    desc=dict(locations=n,load_types=k,vehicle_types=['rigid box truck','tractor trailer'],
              model_scope='Two distinct fleets share every observed consignment limit; exact one-epoch dispatch and type-specific convex post-decision values.',
              paper_difference='Substantive two-vehicle-type extension of the archive single-type (11)-(17). Both can haul each load, with distinct origin inventories, trip margins, repositioning costs, and future values. Bounds and optimum apply to this conditional dispatch decision. Production retains H001 geography, cargo assortment and quantities, and total trucks at each origin. The smallest test fixtures supply a truck of each type at every origin.')
    arrays=dict(coordinates=xy,demand=a['demand'],base_trucks=a['supply'],supply=supply,loaded=loaded,empty=empty,
                width=np.array(widths,dtype='i4'),slope=np.array(slopes,dtype='i4'))
    return desc,arrays


def generate(rng,small):
    if hashlib.sha256(Path(freight449.__file__).read_bytes()).hexdigest()!=ORIGINAL_SHA:
        raise ValueError('P0449 H001 generator changed')
    seed=int.from_bytes(hashlib.sha256(b'ORtopia-H001-20261211-P0449').digest()[:4],'big')
    d,a=freight449.generate(np.random.default_rng(seed),small)
    return extend(d,a,rng)


def structure(d,a):
    live=a['demand']>0
    gap=a['loaded'][0,live]-a['loaded'][1,live]
    return dict(two_costed_available_choices_per_load=bool(np.min(a['supply'])>=1 and np.all(gap!=0) and np.all(a['loaded'][:,live]!=0)),
                different_best_type_by_lane=bool(np.sum(gap<0)>=np.ceil(.05*len(gap)) and np.sum(gap>0)>=np.ceil(.05*len(gap))),
                noninterchangeable_destination_resources=bool(np.any(a['slope'][0]!=a['slope'][1]) and np.all(np.diff(a['slope'],axis=2)>0)),
                whole_class_fleets_covered=bool(np.all(a['width']>0) and np.array_equal(a['width'].sum(axis=1),a['supply'].sum(axis=1))),
                scarce_shared_cargo=bool(np.any(live & (a['demand']<a['supply'].sum(axis=0)[:,None,None]))))


def layout(a):
    n=a['supply'].shape[1];i,j,k=np.nonzero(a['demand'])
    origin=np.r_[np.repeat(np.arange(n),n),i].astype('i4');dest=np.r_[np.tile(np.arange(n),n),j].astype('i4')
    cost=np.column_stack([np.r_[a['empty'][t].ravel(),a['loaded'][t,i,j,k]] for t in range(2)]).T.copy()
    return origin,dest,cost,a['demand'][i,j,k]


def build(env,d,a):
    n=d['locations'];origin,dest,cost,cap=layout(a)
    e=len(origin);seg=a['width'].shape[1];ns=n*seg
    block=e+n+ns;nrows=6*n+len(cap)
    rows=[];cols=[];coefs=[];objectives=[];bounds=[];domain=[]
    local=np.arange(e,dtype='i4')
    for t in range(2):
        offset=t*block;stock=offset+e+np.arange(n,dtype='i4')
        slot=offset+e+n+np.arange(ns,dtype='i4');base=3*n*t
        rows.append(np.r_[base+origin,base+n+dest,base+n+np.arange(n),base+2*n+np.arange(n),
                          base+2*n+np.repeat(np.arange(n),seg),6*n+np.arange(len(cap))].astype('i4'))
        cols.append(np.r_[offset+local,offset+local,stock,stock,slot,offset+local[n*n:]].astype('i4'))
        coefs.append(np.r_[np.ones(2*e),-np.ones(n),np.ones(n),-np.ones(ns),np.ones(len(cap))])
        objectives.append(np.r_[cost[t],np.zeros(n),a['slope'][t].ravel()])
        bounds.append(np.r_[np.full(e+n,np.inf),np.tile(a['width'][t],n)])
        # Integer dispatch determines integer post-decision stocks. Filling
        # convex segments cheapest-first at each integer stock is integral.
        domain.append(np.r_[np.full(e,b'I'),np.full(n+ns,b'C')])
    matrix=sparse.coo_matrix((np.concatenate(coefs),(np.concatenate(rows),np.concatenate(cols))),
                             shape=(nrows,2*block)).tocsc()
    del rows,cols,coefs
    rhs=np.r_[a['supply'][0],np.zeros(2*n),a['supply'][1],np.zeros(2*n),cap]
    model=csc_model(env,matrix,np.concatenate(objectives),np.r_[np.full(6*n,b'='),np.full(len(cap),b'<')],
                    rhs,np.concatenate(domain),ub=np.concatenate(bounds))
    model.Params.Method=1;model.Params.NodeMethod=1
    def read(raw):
        xx=raw.reshape(2,block)
        return dict(dispatch=xx[:,:e],post_stock=xx[:,e:e+n],segment_flow=xx[:,e+n:].reshape(2,n,seg))
    return model,None,read


def verify(d,a,s):
    n=d['locations'];org,dst,cost,cap=layout(a)
    x=np.asarray(s['dispatch']);stock=np.asarray(s['post_stock']);z=np.asarray(s['segment_flow'])
    if x.shape!=cost.shape or stock.shape!=(2,n) or z.shape!=a['slope'].shape:
        return dict(passed=False,objective=0.)
    if any(not np.isfinite(v).all() for v in (x,stock,z)) or np.max(np.abs(x-np.rint(x)))>1.e-5:
        return dict(passed=False,objective=0.)
    x=np.rint(x).astype('i8');left=x[:,n*n:].sum(axis=0)
    ok=bool(np.all(left<=cap) and np.min(x)>=0 and np.all(z>=-1.e-5) and np.all(z<=a['width'][:,None,:]+1.e-5))
    physical=0;segment_cost=float((z*a['slope']).sum())
    for t in range(2):
        source=np.zeros(n,dtype='i8');end=np.zeros_like(source)
        np.add.at(source,org,x[t]);np.add.at(end,dst,x[t]);remain=end.copy()
        ok &= np.array_equal(source,a['supply'][t]) and np.max(np.abs(end-stock[t]))<=1.e-5 and np.max(np.abs(end-z[t].sum(axis=1)))<=1.e-5
        for h,width in enumerate(a['width'][t]):
            take=np.minimum(remain,width);physical+=int(take@a['slope'][t,:,h]);remain-=take
    transport=int(np.sum(x*cost));physical_obj=transport+physical
    return dict(passed=bool(ok and abs(segment_cost-physical)<=.02),objective=physical_obj,vehicle_dispatch_cost=transport,
                continuation_cost=physical,loaded_dispatch_by_type=x[:,n*n:].sum(axis=1).tolist(),
                shared_caps_used_by_both=int(np.sum(np.all(x[:,n*n:]>0,axis=0))))
