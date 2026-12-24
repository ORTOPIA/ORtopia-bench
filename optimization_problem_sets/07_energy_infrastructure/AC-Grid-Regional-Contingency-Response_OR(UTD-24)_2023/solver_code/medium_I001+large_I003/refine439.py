"""Base-state convex AC branch-flow outer relaxation plus nonlinear outage replay.
Only a dual feasible bound from the outer LP is used for the lower bound.
An angle-linearized second optimization proposes controls, never a bound.
"""
import json,math,time,runpy
import numpy as np
from pathlib import Path
from scipy.sparse import coo_matrix
from solve import store

def optimize(d,a,bd):
    import gurobipy as gp
    n=a['n'];m=len(a['I'])
    W=np.arange(n)
    P=n+W;Z=2*n+W;U=3*n+W;V=4*n+W
    Ang=5*n+W
    C=6*n+np.arange(m);S=C+m;T=S+m
    N=6*n+3*m
    lo=np.zeros(N);hi=np.zeros(N)
    lo[W],hi[W]=bd['voltage'][:,:2].T**2
    lo[P],hi[P]=bd['p'].T
    lo[Z]=bd['y'].min(1);hi[Z]=bd['y'].max(1)
    lo[Ang]=-10;hi[Ang]=10;lo[Ang[0]]=hi[Ang[0]]=0
    vmax=max(hi[W])
    lo[C]=lo[S]=-vmax
    hi[C]=hi[S]=vmax
    hi[U]=hi[V]=hi[T]=10000.
    # Upper bound on deviations is redundant for any candidate better
    # than the trivial penalty floor, since generation expenses >=0.
    table=d['penalty']['table'];mix=d['penalty']['delta']
    cost=np.zeros(N);cost[Z]=1.
    for x,k in [(U,'P'),(V,'Q'),(T,'S')]:
        cost[x]=min(table[k+'ViolCost'])*a['base']*mix
    assert min(lo[Z])>=0
    ii=[];jj=[];vv=[];rhs=[]
    def add(expr,b):
        for col,v in expr:
            ii.append(len(rhs));jj.append(col);vv.append(v)
        rhs.append(b)
    def scaled(expr,k): return [(u,k*v)for u,v in expr]
    x,y=bd['x'],bd['y']
    slopes=np.diff(y,axis=1)/np.diff(x,axis=1)
    assert min(np.diff(slopes,axis=1).ravel())>=0
    pp=[[] for _ in W];qq=[[] for _ in W]
    ends=[]
    for k,(i,j) in enumerate(zip(a['I'],a['J'])):
        t,g,b,ch=(a[key][k] for key in ('tap','G','B','charge'))
        pi=[(W[i],g/t**2+a['magG'][k]),(C[k],-g/t),(S[k],-b/t)]
        qi=[(W[i],-(b/t**2+a['magB'][k]+ch)),(C[k],b/t),(S[k],-g/t)]
        pj=[(W[j],g),(C[k],-g/t),(S[k],b/t)]
        qj=[(W[j],-(b+ch)),(C[k],b/t),(S[k],g/t)]
        pp[i]+=pi;qq[i]+=qi;pp[j]+=pj;qq[j]+=qj
        # norm(2c,2s,Wi-Wj)<=Wi+Wj. Tangents are valid globally.
        add([(C[k],2.),(W[i],-1.),(W[j],-1.)],0.)
        for u,p,q in ((i,pi,qi),(j,pj,qj)):
            ends.append((k,u,p,q))
            rate=bd['normal'][k]
            for phi in np.arange(12)*(np.pi/6):
                expr=scaled(p,np.cos(phi))+scaled(q,np.sin(phi))+[(T[k],-1.)]
                if ch!=0.:add(expr+[(W[u],-.5*rate)],.5*rate)
                else:add(expr,rate)
    for i in W:
        for z,mul in enumerate(slopes[i]):
            add([(P[i],mul),(Z[i],-1.)],mul*x[i,z]-y[i,z])
        for sign in (-1,1):
            add([(P[i],sign),(W[i],-sign*a['fixed'][0,i]),(U[i],-1.)]+scaled(pp[i],-sign),sign*a['loads'][0,i])
        add(qq[i]+[(W[i],-a['fixed'][1,i]-bd['bmax'][i]),(V[i],-1.)],bd['q'][i,1]-a['loads'][1,i])
        add(scaled(qq[i],-1.)+[(W[i],a['fixed'][1,i]+bd['bmin'][i]),(V[i],-1.)],a['loads'][1,i]-bd['q'][i,0])
    def optimize_lp(env):
        A=coo_matrix((vv,(ii,jj)),shape=(len(rhs),N)).tocsc()
        b=np.asarray(rhs)
        with gp.Model(env=env) as model:
            x_lp=model.addMVar(N,lb=lo,ub=hi,obj=cost)
            model.addMConstr(A,x_lp,'<',b)
            model.update()
            assert model.NumVars==N and model.NumConstrs==len(rhs)
            model.Params.Threads=1
            model.Params.Method=1
            model.Params.FeasibilityTol=1e-9
            model.Params.OptimalityTol=1e-9
            model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise ValueError(('LP status',model.Status))
            xx=np.asarray(model.getAttr('X'))
            z=np.maximum(0.,-np.asarray(model.getAttr('Pi')))
            red=cost+A.T@z
            bound=-b@z+np.minimum(lo*red,hi*red).sum()
            return xx,float(bound),z
    lower=-1.
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.start()
        for turn in range(8):
            xx,dual,z=optimize_lp(env)
            if dual>lower:
                np.savez_compressed('ac_dual.npz',multipliers=z,turn=turn)
                lower=dual
            before=len(rhs)
            for k,(i,j) in enumerate(zip(a['I'],a['J'])):
                v=np.array([2*xx[C[k]],2*xx[S[k]],xx[W[i]]-xx[W[j]]])
                r=np.linalg.norm(v)
                if r>xx[W[i]]+xx[W[j]]+1.e-9:
                    l,h,t=v/r
                    add([(C[k],2*l),(S[k],2*h),(W[i],t-1),(W[j],-t-1)],0.)
            for k,u,p,q in ends:
                pv,qv=(sum(xx[col]*v for col,v in row)for row in (p,q))
                r=np.hypot(pv,qv)
                norm=a['charge'][k]!=0
                v=math.sqrt(xx[W[u]]) if norm else 1.
                rate=bd['normal'][k]
                if r>xx[T[k]]+rate*v+1.e-9:
                    expr=scaled(p,pv/r)+scaled(q,qv/r)+[(T[k],-1.)]
                    if norm:add(expr+[(W[u],-.5*rate/v)],.5*rate*v)
                    else:add(expr,rate)
            if before==len(rhs):break
        # Omission of arbitrarily large deviations is harmless:
        # every such point already pays at least the following amount.
        lower=min(lower,float(min(cost[U].min(),cost[V].min(),cost[T].min())*10000))
        # Add a local angle approximation ONLY to propose a primal seed.
        vm=bd['voltage'][:,:2].mean(1)
        for k,(i,j) in enumerate(zip(a['I'],a['J'])):
            z=vm[i]*vm[j]
            for sign in (-1,1):
                add([(S[k],sign),(Ang[i],-z*sign),(Ang[j],z*sign)],-sign*z*a['phase'][k])
        xx,_,_=optimize_lp(env)
        return lower-0.02,np.sqrt(xx[W]),xx[Ang]

def refine(d,tier,fn,end):
    root=Path(__file__).resolve().parent
    job=json.loads((root/'jobs.json').read_text())['P0439-'+tier]
    M=runpy.run_path(str(root/'repo'/job['prefix']/'solver_code/ac_ring439.py'))
    a=M['power_arrays'](d);bd=M['bounds439'](d,a)
    lower,v1,t1=optimize(d,a,bd)
    n=a['n']
    v0=bd['voltage'][:,:2].mean(1)
    t0=.018*np.sin(2*np.pi*np.arange(n)/n)
    pack=M['packed']
    def try_step(v,t):
        p=M['branch_power'](a,v,t)[0]+a['loads'][0]+a['fixed'][0]*v*v
        if min(p-bd['p'][:,0])<0 or min(bd['p'][:,1]-p)<0:return None
        rows=len(a['out'])
        theta=np.empty((rows,n));delta=np.zeros(rows)
        need=np.empty_like(theta)
        for k,(e,g) in enumerate(a['out']):
            if k%40==0 and time.monotonic()+4>=end:return None
            if k:theta[k],delta[k],_=M['active_root'](a,v,t,p,e,g)
            else:theta[k]=t
            need[k]=a['loads'][1]-a['fixed'][1]*v**2+M['branch_power'](a,v,theta[k],e)[1]
        qlo,qhi,blo,bhi=M['reactive_limits'](a,bd,v,need)
        b=np.clip(.5*(blo+bhi),bd['bmin'],bd['bmax'])
        q=np.clip(need-b*v*v,qlo,qhi)
        return dict(decision_values=dict(encoding='physical_ac_controls_v1',voltage=pack(v),angle=pack(theta),base_generation=pack(p),
            regulation=pack(delta),shunt=pack(b),reactive_generation=pack(q)))
    best=math.inf;history=[]
    for z in [.8,.52,.33,.18,.08,.03,1.,0.]:
        if time.monotonic()+10>=end:break
        try:cand=try_step(v0+z*(v1-v0),t0+z*(t1-t0))
        except ValueError:continue
        if cand is None:continue
        rep=M['check439'](d,cand)
        if not rep['passed']:continue
        val=float(rep['objective_recomputed'])
        history.append([z,val])
        if val<best:
            best=val
            store('candidate.json',cand)
            store('check_native.json',rep)
        if best<=lower:break
    out=dict(lower_bound=lower,method='AC branch lifted-cone outer cuts and recomputed LP dual; Newton balance and all-outage nonlinear AC replay')
    if best<math.inf:
        assert best+1e-6>=lower
        out['upper_bound']=best+1e-6
    store('ac_line_search.json',history)
    return out

