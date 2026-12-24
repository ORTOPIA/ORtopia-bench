"""One-step HOL dispatch on a rectilinear road network with charging at intersections."""
import numpy as np
from scipy import sparse
from core import csc_model




def price(d,a,vehicle,z):
    nx=len(a['gx'])
    travel=np.abs(a['x'][vehicle]-a['gx'][z%nx])+np.abs(a['y'][vehicle]-a['gy'][z//nx])
    shortage=np.maximum(0,travel[...,None]+a['required'][z]-a['battery'][vehicle,None])
    return d['tradeoff']*(travel[...,None]+shortage/a['rate'][vehicle,None])-a['waiting'][z]


def neighbors(d,a):
    nx=len(a['gx']);ny=len(a['gy']);home=a['home'];gap=min(np.diff(a['gx']).min(),np.diff(a['gy']).min())
    # A road-interior car lies within one grid step of home. Every vertex
    # outside this grid radius has travel time alone above every HOL credit.
    radius=int(np.ceil(a['waiting'].max()/(gap*d['tradeoff'])))+1
    offsets=[(dx,dy) for dx in range(-radius,radius+1) for dy in range(-radius,radius+1) if abs(dx)+abs(dy)<=radius]
    dx,dy=np.array(offsets,dtype='i4').T
    for lo in range(0,len(home),4096):
        vehicles=np.arange(lo,min(len(home),lo+4096),dtype='i4')
        h=home[vehicles,None];xx=h%nx+dx;yy=h//nx+dy
        i,k=np.nonzero((xx>=0)&(xx<nx)&(yy>=0)&(yy<ny))
        z=xx[i,k]+nx*yy[i,k];ids=vehicles[i];cost=price(d,a,ids,z);r,level=np.nonzero(cost<=0)
        yield ids[r],(2*z[r]+level).astype('i4'),cost[r,level]


def structure(d,a):
    nx=len(a['gx']);nz=len(a['required']);h=a['home'];fleet=np.bincount(h,minlength=nz);offset=np.r_[0,fleet.cumsum()[:-1]]
    # In any within-zone assignment, a three-car zone has an idle vehicle
    # and a neighboring one-car zone has an unserved HOL customer. Check pairs
    # where every such combination saves money, independently of a proposed assignment.
    good=0
    for step in (1,-1,nx,-nx):
        origin=np.flatnonzero(fleet==3);dest=origin+step;take=(dest>=0)&(dest<nz)
        if abs(step)==1:take&=origin//nx==dest//nx
        origin,dest=origin[take],dest[take];take=fleet[dest]==1;origin,dest=origin[take],dest[take]
        if len(origin):
            cars=offset[origin,None]+np.arange(3)
            costs=price(d,a,cars,np.broadcast_to(dest[:,None],cars.shape))
            good+=int(np.count_nonzero(costs.max(axis=(1,2))<-1e-6))
    return dict(strictly_profitable_cross_zone_augmentation=bool(good>0),two_charge_levels=bool(np.all(a['required'][:,1]>a['required'][:,0])),
                unique_road_positions=bool(len(np.unique(np.column_stack((a['x'],a['y'])),axis=0))==len(h)),
                charging_can_change_dispatch_price=bool(a['battery'].min()<a['required'].max() and a['battery'].max()>a['required'].max()),
                heterogeneous_waiting=bool(np.ptp(a['waiting'])>0))


def build(env,d,a):
    chunks=list(neighbors(d,a));iv,ic,c=[np.concatenate(parts) for parts in zip(*chunks)];del chunks
    nv=len(a['home']);nc=a['waiting'].size
    v,cust,vdeg,cdeg=np.unique(iv),np.unique(ic),np.bincount(iv,minlength=nv),np.bincount(ic,minlength=nc)
    row_v=np.cumsum(vdeg>0,dtype='i4')-1;row_c=len(v)+np.cumsum(cdeg>0,dtype='i4')-1;nr=len(v)+len(cust)
    idx=np.column_stack((row_v[iv],row_c[ic])).ravel();N=len(iv)
    matrix=sparse.csc_matrix((np.ones(2*N),idx,np.arange(N+1,dtype='i4')*2),shape=(nr,N))
    m=csc_model(env,matrix,c,np.full(nr,b'<'),np.ones(nr),np.full(N,b'B'));m.Params.Method=1
    def reader(raw):
        if np.max(np.abs(raw-np.rint(raw)))>1.1e-5:raise ValueError('Fractional dispatch')
        sent=raw>.5
        return dict(vehicle=iv[sent],customer=ic[sent])
    return m,None,reader


def verify(d,a,s):
    v=s['vehicle'];c=s['customer'];z=c//2
    ok=(len(v)==len(c) and len(np.unique(v))==len(v) and len(np.unique(c))==len(c)
        and np.all((v>=0)&(v<len(a['home']))) and np.all((c>=0)&(c<a['required'].size)))
    if not ok:return dict(passed=False,objective=0.)
    nx=len(a['gx']);distance=np.abs(a['gx'][z%nx]-a['x'][v])+np.abs(a['gy'][z//nx]-a['y'][v])
    charging=np.maximum(0,a['required'][z,c%2]+distance-a['battery'][v])/a['rate'][v]
    obj=d['tradeoff']*(distance+charging).sum()-a['waiting'][z,c%2].sum()
    return dict(passed=True,objective=float(obj),assignments=len(v),cross_zone=int(np.sum(a['home'][v]!=z)),needing_charge=int(np.sum(charging>0)))
