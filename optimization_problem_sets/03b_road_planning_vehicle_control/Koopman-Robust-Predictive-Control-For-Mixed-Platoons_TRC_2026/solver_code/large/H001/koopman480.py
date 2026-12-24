"""Control-dependent matrix-zonotope reachability for coordinated mixed platoons."""
import numpy as np


def calibrate(r,K):
    """Collect distinct nonlinear training and held-out measured trajectories."""
    records=[]
    for s in range(K):
        # State deviations are spacing and speed. The fixed offline ReLU encoder
        # adds a nonlinear third observable; all three auxiliary inputs vary.
        sig=r.integers(-16,17,(64,3));record=sig*1024;x=np.empty((65,2),np.int32);x[0]=r.integers(-120,121,2)
        local=int(r.integers(-3,4))
        for h in range(64):
            g=max(0,x[h,0]+x[h,1]//2)
            nx=np.array([.48*x[h,0]+.19*x[h,1]+.015*g+3.8*sig[h,0]+2.1*sig[h,1],
                         -.13*x[h,0]+(.39+local/64)*x[h,1]+.011*g+4.8*sig[h,0]-.8*sig[h,1]])
            x[h+1]=np.rint(nx).astype(int)
            # The measured ancillary excitation is the innovation of the
            # nonlinear range sensor plus bounded independent quantization;
            # online propagation treats its disturbance as a bounded input.
            old=max(0.,x[h,0]+x[h,1]/2);new=max(0.,x[h+1,0]+x[h+1,1]/2)
            record[h,2]=round(32*(new-.375*old))+sig[h,2]
        records.append((x,record))
    return np.stack([a for a,_ in records]),np.stack([b for _,b in records])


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


def structure(d,a):
    ks=kernels(d,a)
    return dict(offline_six_dimensional_excitation=all(np.linalg.matrix_rank(k['D'])==6 for k in ks),
                nonzero_calibration_radii=all(np.all(k['sig']>0) for k in ks),uncertainty_depends_on_control=all(np.max(abs(k['D'][:,3]))>0 for k in ks),
                matrix_times_prior_generators=all(np.min(k['d'])>0 for k in ks),positive_disturbances_and_projection=min(d['disturbance_radius'],d['perturbation_radius'],d['projection_error'])>0,
                connected_acceleration_differences=d['platoons']>1 and bool(np.all((a['coupling256']>0)&(a['coupling256']<512))),
                heterogeneous_references=bool(np.ptp(a['reference256'])>0))


def assemble(d,a,kk):
    from scipy import sparse
    T,V=d['periods'],d['platoons'];N=T*V;idx=np.arange(N,dtype=np.int32).reshape(T,V)
    u=idx;z=np.stack([idx+(1+j)*N for j in range(3)],axis=2);x=np.stack([idx+(4+j)*N for j in range(2)],axis=2)
    k=a['profile'];A=np.stack([p['A'] for p in kk])[k];B=np.stack([p['B'] for p in kk])[k];H=np.stack([p['H'] for p in kk])[k]
    xx=a['initial256']/256;z0=np.c_[xx,np.maximum(0,xx[:,0]+xx[:,1]/2)/8]
    ref=a['reference256']/256;row=[];col=[];val=[];rhs=[];sense=[];offset=0
    def add(b,s,*terms):
        nonlocal offset
        b=np.asarray(b);q=np.arange(b.size,dtype=np.int32)+offset;offset+=b.size
        for vv,c in terms:
            vv=np.broadcast_to(vv,b.shape).ravel();c=np.broadcast_to(c,b.shape).ravel();keep=c!=0
            row.append(q[keep]);col.append(vv[keep]);val.append(c[keep])
        sense.append(np.full(b.size,s,dtype='S1'));rhs.append(b.ravel())
    for j in range(3):
        const=H[:,j]*a['lead256']/256
        add(const+np.sum(A[:,j]*z0,axis=1),'=',(z[0,:,j],1),(u[0],-B[:,j]))
        if T>1:add(np.broadcast_to(const,(T-1,V)),'=',(z[1:,:,j],1),(u[1:],-B[:,j]),*((z[:-1,:,l],-A[:,j,l]) for l in range(3)))
    for sign in (-1,1):
        if V>1:add(np.broadcast_to(a['coupling256'][1:]/256,(T,V-1)),'<',(u[:,1:],sign),(u[:,:-1],-sign))
        # Necessary for |x-c|+|c-ref|<=limit. The other two facets are x bounds.
        for j in range(2):add(a['state_limit256'][j]/256-sign*ref[:,:,j],'<',(x[:,:,j],sign),(z[:,:,j],-2*sign))
    n=6*N;G=sparse.coo_matrix((np.concatenate(val),(np.concatenate(row),np.concatenate(col))),shape=(offset,n)).tocsr()
    # Keep the actual quadratic tracking objective in both the relaxation and full graph.
    q=np.zeros(n);lin=np.zeros(n);q[x]=a['q'];q[u]=a['r_control'];lin[x]=-2*a['q']*ref
    lb=np.full(n,-np.inf);ub=np.full(n,np.inf);lb[u]=-1;ub[u]=1
    lb[x]=ref-a['state_limit256']/256;ub[x]=ref+a['state_limit256']/256
    return G,lin,np.concatenate(sense),np.concatenate(rhs),lb,ub,q,(u,z,x),float((ref**2*a['q']).sum())


def build(env,d,a):
    import gurobipy as gp
    from core import csc_model
    kk=kernels(d,a);G,c,sign,b,lb,ub,q,(u,z,x),constant=assemble(d,a,kk);qi=np.flatnonzero(q).astype(np.int32)
    m=csc_model(env,G,c,sign,b,np.full(len(c),b'C'),ub=ub,lb=lb,qobj=(q[qi],(qi,qi)));m.ObjCon=constant
    T,V=d['periods'],d['platoons']
    if T*V<=16:
        vs=m.getVars()
        def abs_sum(expr):
            parts=[]
            for v in expr:
                raw=m.addVar(lb=-gp.GRB.INFINITY);absolute=m.addVar()
                m.addConstr(raw==v);m.addGenConstrAbs(absolute,raw);parts.append(absolute)
            return gp.quicksum(parts)
        for i in range(V):
            k=kk[a['profile'][i]];xx=a['initial256'][i]/256;state=[*xx,max(0.,xx[0]+xx[1]/2)/8];sc=[];eps=a['lead256'][i]/256
            for h in range(T):
                zcur=[vs[p] for p in z[h,i]];ext=[*state,vs[u[h,i]],eps,0.]
                aff=[gp.quicksum(w*entry for w,entry in zip(weights,ext)) for weights in k['D']]
                out=[gp.quicksum(w*entry for w,entry in zip(weights,zcur)) for weights in k['E']]
                s=m.addVar();m.addConstr(s==k['fixed']+abs_sum(aff)+k['bd'][:h].sum()+gp.quicksum(k['d'][j]*sc[h-1-j] for j in range(h)));sc.append(s)
                proj=1+abs_sum(out)+k['be'][:h+1].sum()+gp.quicksum(k['e'][j]*sc[h-j] for j in range(h+1))
                for j in range(2):
                    rad=k['bc'][:h+1,j].sum()+gp.quicksum(k['c'][l,j]*sc[h-l] for l in range(h+1))+k['output_error']*proj
                    center=zcur[j];ref=a['reference256'][h,i,j]/256;lim=a['state_limit256'][j]/256
                    m.addConstr(vs[x[h,i,j]]<=center+rad);m.addConstr(vs[x[h,i,j]]>=center-rad)
                    m.addConstr(center+rad<=ref+lim);m.addConstr(center-rad>=ref-lim)
                state=zcur
        m.Params.FeasibilityTol=1e-8;m.Params.OptimalityTol=1e-8
    def read(raw):return dict(controls=raw[u],states=raw[x])
    m.update();return m,None,read


def verify(d,a,sol):
    u,x=sol['controls'],sol['states'];T,V=d['periods'],d['platoons']
    if u.shape!=(T,V) or x.shape!=(T,V,2) or not np.isfinite(u).all() or not np.isfinite(x).all():return dict(passed=False,objective=0)
    lo,hi=propagation(d,a,u);ref=a['reference256']/256;lim=a['state_limit256']/256
    err=max(0.,float(np.max(lo-x)),float(np.max(x-hi)),float(np.max(ref-lim-lo)),float(np.max(hi-ref-lim)),float(np.abs(u).max()-1))
    if V>1:err=max(err,float(np.max(np.abs(np.diff(u,axis=1))-a['coupling256'][1:]/256)))
    return dict(passed=bool(err<2e-6),objective=float(((x-ref)**2*a['q']).sum()+a['r_control']*(u*u).sum()),maximum_reachability_violation=err)


def budget_search(d,a,root,model):
    from koopman480_bounds import search
    return search(d,a,root,model)


def replay_budget(root,d,a,solution):
    from koopman480_bounds import replay
    return replay(d,a,solution)
