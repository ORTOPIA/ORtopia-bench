"""P0480 registered large-instance feasibility checks."""

import numpy as np

def identify(d,a):
    records=[]
    for obs,inp in zip(a['offline_state256'],a['offline_inputs16384']):
        x=obs.T/256;z=np.vstack((x,np.maximum(0,x[0]+x[1]/2)/8));ctrl=inp.T/16384
        phi=np.vstack((z[:,:-1],ctrl));T=d['identification_periods'];D=np.linalg.pinv(phi[:,:T]);E=np.linalg.pinv(z[:,1:T+1])
        center=z[:,1:T+1]@D;proj=np.hstack((np.eye(2),np.zeros((2,1))))
        # Training measurement x is exactly the first two lifted coordinates,
        # so X+ Z+^dagger is this projection under the full row-rank premise.
        if np.linalg.norm(x[:,1:T+1]@E-proj,np.inf)>1e-9 or np.linalg.matrix_rank(phi[:,:T])!=6:raise ValueError('Invalid offline fit')
        resid=np.abs(z[:,T+1:]-center@phi[:,T:]).max(axis=1);sigma=np.ceil(resid*4096)/4096
        records.append((center,D,proj,E,sigma))
    return records

def kernels(d,a):
    """Closed-form support radii for every propagated generator, including products."""
    T=d['periods'];all_k=[]
    for M,D,C,E,sig in identify(d,a):
        A=M[:,:3];B=M[:,3];H=M[:,4];J=M[:,5];dr=d['disturbance_radius'];pr=d['perturbation_radius'];out=d['projection_error']
        # Each matrix-error generator has just one nonzero output row. Its
        # products with all old generators are collinear on that output axis.
        # At each update retain A^j H, A^j J and A^j diag(sigma) separately.
        DP=D[:,:3];hDG=[];hCG=[];hEG=[];baseD=[];baseC=[];baseE=[];power=np.eye(3)
        for lag in range(T):
            mats=(DP@power,C@power,E@power)
            for mm,rr,base in zip(mats,(hDG,hCG,hEG),(baseD,baseC,baseE)):
                vals=np.abs(mm*sig).sum(axis=1);const=np.abs(mm@H)*dr+np.abs(mm@J)*pr
                rr.append(float(vals.sum()) if rr is not hCG else vals)
                base.append(float(const.sum()) if base is not baseC else const)
            power=power@A
        all_k.append(dict(A=A,B=B,H=H,J=J,C=C,D=D,E=E,sig=sig,d=np.array(hDG),c=np.array(hCG),e=np.array(hEG),
                          bd=np.array(baseD),bc=np.array(baseC),be=np.array(baseE),fixed=1+np.abs(D[:,4]).sum()*dr+np.abs(D[:,5]).sum()*pr,
                          output_error=out))
    return all_k

def propagation(d,a,u,kk=None):
    T,V=d['periods'],d['platoons'];kk=kernels(d,a) if kk is None else kk
    lo=np.empty((T,V,2));hi=np.empty_like(lo)
    for kind,k in enumerate(kk):
        ids=np.flatnonzero(a['profile']==kind)
        if not len(ids):continue
        x=a['initial256'][ids]/256;z=np.c_[x,np.maximum(0,x[:,0]+x[:,1]/2)/8];eps=a['lead256'][ids]/256
        scal=np.zeros((T,len(ids)))
        for h in range(T):
            ext=np.c_[z,u[h,ids],eps,np.zeros(len(ids))]
            sc=k['fixed']+np.abs(ext@k['D'].T).sum(axis=1)
            if h:sc+=k['bd'][:h].sum()+k['d'][:h][::-1]@scal[:h]
            scal[h]=sc;z=z@k['A'].T+u[h,ids,None]*k['B']+eps[:,None]*k['H']
            base=z@k['C'].T;hh=scal[:h+1][::-1]
            rad=k['bc'][:h+1].sum(axis=0)+hh.T@k['c'][:h+1]
            output_scale=1+np.abs(z@k['E'].T).sum(axis=1)+k['be'][:h+1].sum()+k['e'][:h+1]@hh
            rad+=k['output_error']*output_scale[:,None];lo[h,ids]=base-rad;hi[h,ids]=base+rad
    return lo,hi

def batched_propagation(d,a,u):
    """Evaluate the same generator recurrences in bounded batches of cars."""
    T,V=d['periods'],d['platoons']
    dr,pr=d['disturbance_radius'],d['perturbation_radius']
    lo=np.empty((T,V,2));hi=np.empty_like(lo)
    fits=identify(d,a)
    for first in range(0,V,512):
        ids=slice(first,min(first+512,V))
        M,D,C,E,sig=map(np.stack,zip(*(fits[j] for j in a['profile'][ids])))
        A,B,H,J=M[:,:,:3],M[:,:,3],M[:,:,4],M[:,:,5]
        g=len(A);power=np.broadcast_to(np.eye(3),(g,3,3))
        hd,hc,he=(np.zeros(shape) for shape in ((T,g),(T,g,2),(T,g)))
        bd,bc,be=(np.zeros_like(x) for x in (hd,hc,he))
        for lag in range(T):
            for op,h,b in ((D[:,:,:3],hd,bd),(C,hc,bc),(E,he,be)):
                mm=op@power
                vals=np.abs(mm*sig[:,None,:]).sum(axis=2)
                rhs=np.abs(mm@H[:,:,None])[:,:,0]*dr+np.abs(mm@J[:,:,None])[:,:,0]*pr
                h[lag]=vals if h is hc else vals.sum(axis=1)
                b[lag]=rhs if b is bc else rhs.sum(axis=1)
            power=power@A
        fixed=1+np.abs(D[:,:,4]).sum(axis=1)*dr+np.abs(D[:,:,5]).sum(axis=1)*pr
        x=a['initial256'][ids]/256
        z=np.c_[x,np.maximum(0,x[:,0]+x[:,1]/2)/8]
        eps=a['lead256'][ids]/256
        scal=np.zeros((T,g))
        for h in range(T):
            ext=np.c_[z,u[h,ids],eps,np.zeros(g)]
            sc=fixed+np.abs(D@ext[:,:,None])[:,:,0].sum(axis=1)
            if h:
                sc+=bd[:h].sum(axis=0)+(hd[:h][::-1]*scal[:h]).sum(axis=0)
            scal[h]=sc
            z=(A@z[:,:,None])[:,:,0]+u[h,ids,None]*B+eps[:,None]*H
            base=(C@z[:,:,None])[:,:,0];hh=scal[:h+1][::-1]
            rad=bc[:h+1].sum(axis=0)+(hh[:,:,None]*hc[:h+1]).sum(axis=0)
            outscale=1+np.abs(E@z[:,:,None])[:,:,0].sum(axis=1)+be[:h+1].sum(axis=0)+(he[:h+1]*hh).sum(axis=0)
            rad+=d['projection_error']*outscale[:,None]
            lo[h,ids]=base-rad;hi[h,ids]=base+rad
    return lo,hi

def verify(d,a,sol):
    a=dict(a)
    u,x=sol['controls'],sol['states'];T,V=d['periods'],d['platoons']
    if u.shape!=(T,V) or x.shape!=(T,V,2) or not np.isfinite(u).all() or not np.isfinite(x).all():return dict(passed=False,objective=0)
    if np.max(np.abs(u.astype(float)))>=1+2e-6:return dict(passed=False,objective=0)
    lo,hi=batched_propagation(d,a,u) if V>=64 else propagation(d,a,u)
    ref=a['reference256']/256;lim=a['state_limit256']/256
    err=max(0.,float(np.max(lo-x)),float(np.max(x-hi)),float(np.max(ref-lim-lo)),float(np.max(hi-ref-lim)),float(np.abs(u).max()-1))
    if V>1:err=max(err,float(np.max(np.abs(np.diff(u,axis=1))-a['coupling256'][1:]/256)))
    return dict(passed=bool(err<2e-6),objective=float(((x-ref)**2*a['q']).sum()+a['r_control']*(u*u).sum()),maximum_reachability_violation=err)
