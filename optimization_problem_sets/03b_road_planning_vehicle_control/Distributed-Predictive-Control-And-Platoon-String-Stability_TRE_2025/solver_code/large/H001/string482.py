"""A nonstationary rolling-controller snapshot with coupled sliding surface and full norm cost."""
import numpy as np
from scipy import sparse
from core import csc_model

DT=1/16
E=65536
SD=128*E




def pattern():
    pulse=np.repeat([1,-1,-1,1],8).astype(np.int64);v=np.r_[0,np.cumsum(pulse)];p=np.r_[0,np.cumsum(v[:-1])]
    if v[-1] or p[-1]:raise ValueError('Reference segments fail to join')
    return pulse,p[:-1],v[:-1]


def forecasts(d,a):
    pulse,pp,vv=pattern();amp=a['assumed_block_accel128'].astype('i8')
    # Published assumed states expressed in a frame travelling at the base speed.
    # One position tick is 1/32768 m and one speed tick is 1/2048 m/s.
    t=lambda factor:np.vstack([(amp[:,None,:]*factor[None,:,None]).reshape(-1,3),np.zeros((1,3),np.int64)])
    p=t(pp);v=t(vv);e=2*(p[:,1]-p[:,0])+32*v[:,1]
    sf=32*e+int(a['history256'][1])*(32*E//256)+np.cumsum(e)
    sf[-1]=0  # communicated terminal extension of the upstream sliding trajectory
    return p,v,sf


def tube(d,a):
    w=d['disturbance_radius'];dt=d['dt'];A=np.array([[1,dt],[0,1]]);B=np.array([0,dt]);K=np.array(d['feedback'])
    Ac=A+np.outer(B,K);G=np.stack([B*w,Ac@B*w],axis=1)
    if not np.array_equal(Ac@Ac,np.zeros((2,2))):raise ValueError('Tube certificate is not RPI')
    # Minkowski interval support for both actual input tightening terms and state widths.
    limit=float(a['actual_input_half']-abs(K@G).sum()-abs(d['kd'])*w)
    xmax=float(a['actual_position_pad']-abs(G[0]).sum());vmax=float(a['actual_speed_half']-abs(G[1]).sum())
    return G,limit,xmax,vmax


def structure(d,a):
    _,limit,pmax,vmax=tube(d,a);pp,vv,sf=forecasts(d,a)
    return dict(all_controls_free=limit>0,positive_tube_and_both_input_tightenings=d['disturbance_radius']>0 and d['kd']!=0 and pmax>0 and vmax>0,
                distinct_upstream_trajectories=bool(np.any(pp[:,0]!=pp[:,1])),nonconstant_assumed_own_speed=bool(vv[:,2].min()<vv[:,2].max()),
                upstream_sliding_surface_changes=bool(np.ptp(sf)>0),nonzero_initial_sliding_cost=3*int(a['history256'][1])!=4*int(a['history256'][0]),
                source_two_distinct_in_neighbors=(d['predecessors']==[0,1]),non_diagonal_state_norm=True)


def assemble(d,a):
    T=d['stages'];i=np.arange(T+1,dtype=np.int32);p=i;v=i+T+1;h=i+2*(T+1);u=i[:-1]+3*(T+1);s=u+T;au=s+T;cone=au+T
    n=int(cone[-1])+1;pp,vv,sf=forecasts(d,a);cp=(pp[:,0]+pp[:,1])/E;up=.75*sf/(32*E)
    ownp=pp[:-1,2]/32768;ownv=vv[:-1,2]/2048;row=[];col=[];vals=[];rhs=[];sg=[];nr=0
    def add(b,sense,*terms):
        nonlocal nr
        b=np.atleast_1d(b).ravel();ii=np.arange(b.size,dtype=np.int32)+nr;nr+=b.size
        for x,k in terms:
            x=np.asarray(x).ravel();w=np.broadcast_to(k,x.shape);row.append(ii);col.append(x);vals.append(w)
        rhs.append(b);sg.append(np.full(len(b),sense,dtype='S1'))
    add([0],'=',(p[:1],1));add([0],'=',(v[:1],1))
    add(np.zeros(T),'=',(p[1:],1),(p[:-1],-1),(v[:-1],-DT));add(np.zeros(T),'=',(v[1:],1),(v[:-1],-1),(u,-DT))
    add([a['history256'][0]/256-cp[0]/32],'=',(h[:1],1),(p[:1],-1/32),(v[:1],-1.5/32))
    add(-cp[1:]/32,'=',(h[1:],1),(h[:-1],-1),(p[1:],-1/32),(v[1:],-1.5/32))
    add([up[-1]+cp[-1]],'=',(h[-1:],1),(p[-1:],1),(v[-1:],1.5))
    for sign in (-1,1):
        add(sign*(up[:-1]+cp[:-1]),'>',(s,1),(h[:-1],sign),(p[:-1],sign),(v[:-1],1.5*sign))
        add(np.zeros(T),'>',(au,1),(u,-sign))
        for z,w in [(1,0),(0,1),(.6,.8),(.8,-.6)]:
            pv=sign*z;sv=sign*(.5*z+2*w)
            if not pv:add(-sv*ownv,'>',(cone,1),(v[:-1],-sv))
            else:add(-pv*ownp-sv*ownv,'>',(cone,1),(p[:-1],-pv),(v[:-1],-sv))
    mat=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(row),np.concatenate(col))),shape=(nr,n)).tocsr()
    obj=np.zeros(n);obj[s]=.5;obj[au]=.125;obj[cone]=1
    G,limit,pmax,vmax=tube(d,a);lb=np.full(n,-np.inf);ub=np.full(n,np.inf)
    lb[p]=-pmax-i*DT*d['base_speed'];ub[p]=pmax+(T-i)*DT*d['base_speed'];lb[v]=-vmax;ub[v]=vmax
    lb[u]=-limit;ub[u]=limit;lb[s]=0;lb[au]=0;lb[cone]=0
    return mat,obj,np.concatenate(sg),np.concatenate(rhs),lb,ub,(p,v,h,u,s,au,cone)


def build(env,d,a):
    import gurobipy as gp
    M,c,sg,b,lb,ub,(p,v,h,u,s,au,cone)=assemble(d,a);m=csc_model(env,M,c,sg,b,np.full(len(c),b'C'),ub=ub,lb=lb)
    if d['stages']<=160:
        vs=m.getVars();pp,vv,_=forecasts(d,a)
        for t,k in enumerate(cone):
            e=vs[p[t]]-pp[t,2]/32768+.5*(vs[v[t]]-vv[t,2]/2048);f=2*(vs[v[t]]-vv[t,2]/2048)
            a1=m.addVar(lb=-gp.GRB.INFINITY);a2=m.addVar(lb=-gp.GRB.INFINITY);m.addConstr(a1==e);m.addConstr(a2==f)
            m.addQConstr(a1*a1+a2*a2<=vs[k]*vs[k])
        m.Params.BarQCPConvTol=1e-6;m.Params.NumericFocus=1
    m.update()
    return m,None,lambda raw:dict(controls=raw[u])


def verify(d,a,sol):
    u=np.asarray(sol['controls'],float);T=d['stages']
    if u.shape!=(T,) or not np.isfinite(u).all():return dict(passed=False,objective=0)
    pp,vv,sf=forecasts(d,a);v=np.r_[0,np.cumsum(u)*DT];p=np.r_[0,np.cumsum(v[:-1])*DT]
    e=p+1.5*v-(pp[:,0]+pp[:,1])/E;s=.75*sf/(32*E)-e-a['history256'][0]/256-np.cumsum(e)/32
    _,um,pm,vm=tube(d,a);road=p+np.arange(T+1)*d['base_speed']*DT
    diff=v[:-1]-vv[:-1,2]/2048;obj=.5*abs(s[:-1]).sum()+.125*abs(u).sum()+np.hypot(p[:-1]-pp[:-1,2]/32768+.5*diff,2*diff).sum()
    err=max(0.,abs(s[-1]),abs(u).max()-um,abs(v).max()-vm,-pm-road.min(),road.max()-T*d['base_speed']*DT-pm)
    return dict(passed=bool(err<2e-5),objective=float(obj),terminal_sliding_error=float(s[-1]),maximum_violation=float(err))


def budget_search(d,a,root,model):
    from string482_bounds import search
    return search(d,a,root,model)


def replay_budget(root,d,a,solution):
    from string482_bounds import replay
    return replay(d,a,solution)
