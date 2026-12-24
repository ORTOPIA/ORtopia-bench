"""Coordinated vehicle trajectories for the two-ellipsoid relaxed SDP (68)-(78)."""
import numpy as np
from scipy import sparse
from core import csc_model




def parameters(a):
    m=a['whitened_mean'].astype(np.int64);L=a['observation_factor'].astype(np.int64)
    mu=np.einsum('pij,pj->pi',L,m)
    tr=5*(L*L).sum(axis=(1,2))-(mu*mu).sum(axis=1)
    return m,L,mu,tr


def structure(d,a):
    m,L,_,_=parameters(a);rho=(m*m).sum(axis=1)
    # After whitening, the centers are m/2 and 2m; both ellipsoids
    # have a strictly common point m. Their farthest axial points each
    # lie strictly outside the opposite ellipsoid at rho in {1,2,3}.
    delta=1.5*np.sqrt(rho);r1=np.sqrt(5-.75*rho)
    return dict(full_rank_sample_covariances=bool(np.all(np.diagonal(L,axis1=1,axis2=2)>0)),
                both_moment_ellipsoids_essential=bool(np.all((delta+r1>2)&(delta+2>r1)&(delta<r1+2))),
                correlated_observation_components=bool(np.any(np.tril(L,-1))),
                mixed_red_and_green=bool(a['red'].any() and (~a['red']).any()) if d['stages']>10 else True,
                connected_multi_vehicle_headway=d['vehicles']>1,positive_and_negative_controls=d['acceleration_limit']>0)


def assemble(d,a):
    T,V=d['stages'],d['vehicles'];N=T*V;idx=np.arange(N,dtype=np.int32).reshape(T,V);flat=idx.ravel()
    # Include the terminal state at t=PH+1 required by printed (74).
    p=np.arange(N+V,dtype=np.int32).reshape(T+1,V);v=p+len(p.ravel());u=idx+2*(N+V);epi=u+N
    nv=int(epi[-1,-1]+1);r=[];c=[];values=[];rhs=[];sense=[];off=0
    def rows(b,s,*entries):
        nonlocal off
        b=np.atleast_1d(b).ravel();ids=np.arange(len(b),dtype=np.int32)+off;off+=len(b)
        for cols,k in entries:
            cols=np.asarray(cols).ravel();coef=np.broadcast_to(np.asarray(k).ravel(),cols.shape)
            mask=coef!=0;r.append(ids[mask]);c.append(cols[mask]);values.append(coef[mask])
        rhs.append(b);sense.append(np.full(len(b),s,dtype='S1'))
    rows(np.zeros(V),b'=',(p[0],1));rows(a['initial_speed32']/32,b'=',(v[0],1))
    rows(np.zeros(N),b'=',(v[1:],1),(v[:-1],-1),(u,-.5))
    rows(np.zeros(N),b'=',(p[1:],1),(p[:-1],-1),(v[:-1],-.5),(u,-.125))
    mean=a['preceding_mean128'];rows((mean-a['headway_margin128'])/128-d['jam'],b'<',(p[:-1],1),(v[:-1],1))
    red=a['red'];rows((mean[red]-a['raw_margin128'][red])/128-d['jam'],b'<',(p[:-1][red],1))
    rows(np.broadcast_to(a['physical_gap_margin128'][1:]/128,(T,V-1)),b'<',(p[:-1,1:],1),(v[:-1,1:],1),(p[:-1,:-1],-1))
    # Two certified supporting points give a finite outer relaxation used by
    # the production bound search. The physical certificate code evaluates
    # both complete ellipsoids continuously for all feasible trajectories.
    m,L,mu,tr=parameters(a);pc=a['profile'].ravel()
    for direction in (0,1,-1):
        z=m.astype(float).copy();z[:,0]+=.0625*direction
        world=np.einsum('pij,pj->pi',L,z)/4
        b=tr/16+np.sum(world*mu/4,axis=1);gp=-2*(world[:,0]+world[:,2]);gv=-2*(world[:,0]+world[:,1]+world[:,3])
        rows(b[pc],b'>',(epi,1),(p[:-1],-gp[pc]),(v[:-1],-gv[pc]))
    A=sparse.coo_matrix((np.concatenate(values),(np.concatenate(r),np.concatenate(c))),shape=(off,nv)).tocsr();A.eliminate_zeros()
    obj=np.zeros(nv);obj[epi]=1;lb=np.full(nv,-np.inf);ub=np.full(nv,np.inf)
    lb[u]=-1;ub[u]=1;lb[v[:-1]]=-d['base_speed'];ub[v[:-1]]=a['speed_limit32']/32.
    return (A,obj,np.concatenate(sense),np.concatenate(rhs),np.full(nv,b'C'),ub),lb,(p,v,u,epi)


def build(env,d,a):
    import gurobipy as gp
    spec,lb,(p,v,u,epi)=assemble(d,a);model=csc_model(env,*spec,lb=lb);model.Params.Method=1
    T,V=d['stages'],d['vehicles'];small=T*V<=128;splits=[]
    if small:
        vs=model.getVars();m,L,mu,tr=parameters(a)
        for h,k in np.ndindex((T,V)):
            j=a['profile'][h,k];w=m[j];ell=L[j]/4;state=[vs[p[h,k]]+vs[v[h,k]],vs[v[h,k]],vs[p[h,k]],vs[v[h,k]]]
            delta=[sum(ell[o,i]*(mu[j,o]/4-2*state[o]) for o in range(4)) for i in range(4)]
            z=model.addVars(4,lb=-gp.GRB.INFINITY);splits.append([z[i] for i in range(4)])
            rest=[delta[i]-z[i] for i in range(4)];r1=model.addVar();r2=model.addVar()
            root=np.linalg.cholesky(5*np.eye(4)-.75*np.outer(w,w)).T
            side1=model.addVars(4,lb=-gp.GRB.INFINITY);side2=model.addVars(4,lb=-gp.GRB.INFINITY)
            for i in range(4):
                model.addConstr(side1[i]==sum(root[i,jj]*z[jj] for jj in range(4)))
                model.addConstr(side2[i]==2*rest[i])
            model.addQConstr(gp.quicksum(side1[i]*side1[i] for i in range(4))<=r1*r1)
            model.addQConstr(gp.quicksum(side2[i]*side2[i] for i in range(4))<=r2*r2)
            model.addConstr(vs[epi[h,k]]>=tr[j]/16+sum(w[i]*(.5*z[i]+2*rest[i]) for i in range(4))+r1+r2)
        model.update();model.Params.Method=2;model.Params.BarQCPConvTol=1e-9
    def read(raw):
        sp=np.array([[raw[x.index] for x in row] for row in splits]).reshape(T,V,4) if small else np.zeros((T,V,4))
        return dict(controls=raw[u],split=sp)
    return model,None,read


def verify(d,a,sol):
    u=sol['controls'];split=sol['split'];T,V=d['stages'],d['vehicles']
    if u.shape!=(T,V) or split.shape!=(T,V,4) or not np.isfinite(u).all() or not np.isfinite(split).all():return dict(passed=False,objective=0)
    p=np.zeros(V);v=a['initial_speed32']/32;total=0.;err=max(0.,float(np.max(np.abs(u)-1)));m,L,mu,tr=parameters(a)
    for h in range(T):
        typ=a['profile'][h];w=m[typ];s=split[h];limit=a['preceding_mean128'][h]/128-d['jam'];red=a['red'][h]
        err=max(err,(p+v+a['headway_margin128'][h]/128-limit).max(),(v-a['speed_limit32'][h]/32).max(),(-d['base_speed']-v).max(),
                (p[1:]+v[1:]-p[:-1]-a['physical_gap_margin128'][1:]/128).max())
        if red.any():err=max(err,(p[red]+a['raw_margin128'][h,red]/128-limit[red]).max())
        y=mu[typ]/4-2*np.stack((p+v,v,p,v),axis=1);delta=np.einsum('nij,ni->nj',L[typ]/4,y);rest=delta-s
        dot=(s*w).sum(axis=1);total+=np.sum(tr[typ]/16+.5*dot+2*np.sum(w*rest,axis=1)+np.sqrt(5*(s*s).sum(axis=1)-.75*dot**2)+2*np.linalg.norm(rest,axis=1))
        p=p+.5*v+.125*u[h];v=v+.5*u[h]
    return dict(passed=bool(err<1e-5),objective=float(total),maximum_motion_violation=float(err))


def budget_search(d,a,root,model):
    from ecosdp477_bounds import search
    return search(d,a,root,model)


def replay_budget(root,d,a,solution):
    from ecosdp477_bounds import replay
    return replay(d,a,solution)
