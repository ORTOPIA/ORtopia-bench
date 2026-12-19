"""P0039 registered large-instance feasibility checks."""

import numpy as np

def coefficients(a):
    M=a['zones'];lam=a['intensity']/100.;m=a['margin']/100.;alpha=a['speed_cost']/100.;k=a['network_cost']/100.
    seq=np.arange(1,int(M.max())+1,dtype=float);h=np.r_[0,np.cumsum(1/np.sqrt(seq))][M];hm=np.r_[0,np.cumsum(np.sqrt(seq))][M]
    A=2*lam*m*h/np.sqrt(M.astype(float));B=2*lam*alpha*(2*hm-h)/M.astype(float)**1.5
    z=A/(5*B);H=(4*A/5)*(np.pi*z)**.25
    return A,B,k,z,H

def resource_pairs(d,a):
    idx=np.arange(a['zones'].size,dtype=np.int32).reshape(a['zones'].shape)
    result=[]
    for axis,rate,capacity in ((2,'support_h','h_capacity'),(1,'support_v','v_capacity'),(0,'maintenance','t_capacity')):
        left=[slice(None)]*3;right=left.copy();left[axis]=slice(None,-1);right[axis]=slice(1,None)
        left,right=tuple(left),tuple(right)
        result.append((idx[left].ravel(),idx[right].ravel(),a[rate][left].ravel()/100.,a[rate][right].ravel()/100.,a[capacity].ravel()/100.))
    return result

def verify(d,archive,s):
    a=dict(archive) if hasattr(archive,'files') else archive
    n=s['network'];beta=s['coverage'];speed=s['speed']
    if any(v.shape!=a['zones'].shape or not np.isfinite(v).all() for v in (n,beta,speed)):
        return dict(passed=False,objective=0.)
    peak=float(max(0.,-n.min(),-beta.min(),-speed.min(),(n*beta-np.pi).max()))
    scale=min(1.,np.pi/max(np.pi,float((n*beta).max())))
    for axis,rate,capacity in ((2,'support_h','h_capacity'),(1,'support_v','v_capacity'),(0,'maintenance','t_capacity')):
        usage=n*(a[rate]/100.)
        left=np.take(usage,np.arange(usage.shape[axis]-1),axis=axis)
        right=np.take(usage,np.arange(1,usage.shape[axis]),axis=axis)
        peak=max(peak,float((left+right-a[capacity]/100.).max(initial=0.)))
        ratio=np.divide(a[capacity]/100.,left+right,out=np.full_like(left,np.inf),where=left+right>0)
        scale=min(scale,float(ratio.min(initial=np.inf)))
    # Evaluate the printed revenue and delivery-cost functions at the exported
    # promises, including feasible hypograph points prior to a proof of optimality.
    A,B,k,_,H=coefficients(a)
    root=np.sqrt(beta*speed);revenue=A*n*root
    cost=B*n*root*beta*speed**2+k*n*n
    value=float(np.sum(revenue-cost))
    # Every nonnegative multiplier gives a global upper bound. The reduced
    # utility is 2k-strongly concave, so a single quadratic support at n also
    # bounds the supremum when stationarity is slightly imperfect.
    prices=s['resource_dual'];groups=resource_pairs(d,a);count=sum(len(row[0]) for row in groups)
    if len(prices) not in (0,count) or not np.isfinite(prices).all() or np.any(prices<0):
        return dict(passed=False,objective=value)
    charge=np.zeros(n.size);credits=0.;offset=0
    if len(prices):
        for i,j,p,q,b in groups:
            y=prices[offset:offset+len(i)];offset+=len(i)
            np.add.at(charge,i,p*y);np.add.at(charge,j,q*y);credits+=float(np.dot(y,b))
    charge=charge.reshape(n.shape)
    x=np.maximum(n,1e-10)
    reduced=H*x**.75-k*x*x
    derivative=.75*H/x**.25-2*k*x-charge
    upper=float(credits+np.sum(reduced-charge*x+derivative**2/(4*k)))
    padding=5e-12*(1+abs(credits)+np.sum(abs(reduced)+abs(charge*x)+derivative**2/(4*k)))
    upper+=float(padding)
    scale*=1-3e-14
    lower=float(np.sum(scale*(revenue-B*n*root*beta*speed**2)-k*(scale*n)**2))-float(padding)
    closed=upper>=lower and upper-lower<=3e-6*max(1.,abs(value))
    required=bool(s['solver_optimal'][0])
    return dict(passed=bool(peak<1e-5 and np.isfinite(value) and (not required or (closed and len(prices)==count))),
                objective=value,max_violation=peak,global_upper_from_concavity=upper,global_lower_by_feasible_scaling=lower,
                verified_network_scale=scale,certified_absolute_gap=upper-lower,
                all_shared_constraints_priced=bool(len(prices)==count),closed_to_numerical_tolerance=closed)
