"""Substantive extension of the retail-drone network model to shared regional resources."""
import numpy as np
from scipy import sparse
from core import csc_model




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


def structure(d,a):
    _,_,k,z,H=coefficients(a);n=(3*H/(8*k))**.8
    groups=resource_pairs(d,a);violated=[]
    for i,j,u,v,b in groups:
        violated.append(int(np.count_nonzero(u*n.ravel()[i]+v*n.ravel()[j]>b)))
    return dict(positive_source_economics=bool(np.all(H>0) and np.all(z>0) and np.all(k>0)),
                different_market_regimes=bool(np.ptp(a['zones'])>1 and np.ptp(a['intensity'])>10),
                adjacent_areas_share_resources=bool(len(groups[0][0])>0 and len(groups[1][0])>0),
                shifts_share_maintenance=bool(len(groups[2][0])>0),
                standalone_optima_compete=bool(sum(violated)>0 and (d['periods']<=2 or min(violated)>0)))


def build(env,d,a):
    import gurobipy as gp
    _,_,k,z,H=coefficients(a);N=k.size
    n=np.arange(N,dtype=np.int32);u=n+N;t=n+2*N
    groups=resource_pairs(d,a)
    # Each physical resource row couples the capacities of two market/shift entries.
    ls=np.concatenate([p[0] for p in groups]);rs=np.concatenate([p[1] for p in groups])
    wl=np.concatenate([p[2] for p in groups]);wr=np.concatenate([p[3] for p in groups]);cap=np.concatenate([p[4] for p in groups]);del groups
    row=np.arange(len(cap),dtype=np.int32)
    mat=sparse.coo_matrix((np.r_[wl,wr],(np.r_[row,row],np.r_[ls,rs])),shape=(len(row),3*N))
    limit=np.full(N,np.inf);np.minimum.at(limit,ls,cap/wl);np.minimum.at(limit,rs,cap/wr)
    del ls,rs,wl,wr
    obj=np.r_[np.zeros(2*N),H.ravel()];ub=np.r_[limit,np.sqrt(limit),limit**.75]
    model=csc_model(env,mat,obj,np.full(len(row),b'<'),cap,np.full(3*N,b'C'),ub,maximize=True,qobj=(-k.ravel(),(n,n)))
    del mat
    variables=model.getVars()
    for start in range(0,N,4096):
        group=slice(start,start+4096)
        nn,uu,tt=[gp.MVar.fromlist([variables[int(h)] for h in v[group]]) for v in (n,u,t)]
        # u² <= n and t² <= n*u with all variables nonnegative represent t <= n^(3/4) exactly.
        model.addConstr(uu*uu<=nn)
        model.addConstr(tt*tt<=nn*uu)
    model.Params.NonConvex=0;model.Params.Method=2;model.Params.BarQCPConvTol=1e-9;model.Params.QCPDual=1
    shape=a['zones'].shape
    def read(x):
        density=np.maximum(x[n],0.).reshape(shape);utility=np.maximum(x[t],0.).reshape(shape)
        ratio=np.divide(utility,density,out=np.zeros_like(utility),where=density>0)
        beta=np.pi*ratio**4
        speed=np.sqrt(np.divide(z,beta,out=np.zeros_like(beta),where=beta>0))
        required=False
        try:
            required=model.Status==gp.GRB.OPTIMAL
            dual=np.maximum(0.,model.getAttr('Pi')) if required else np.empty(0)
        except (AttributeError,gp.GurobiError):
            dual=np.empty(0)
        return dict(network=density,coverage=beta,speed=speed,resource_dual=dual,
                    solver_optimal=np.array([bool(required)],dtype=np.int8))
    return model,None,read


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
