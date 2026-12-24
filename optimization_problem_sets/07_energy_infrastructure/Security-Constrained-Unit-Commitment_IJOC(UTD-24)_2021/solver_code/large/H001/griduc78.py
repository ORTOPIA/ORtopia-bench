"""P0078: one physical 24-hour N-1 SCUC, unique units, full Appendix A."""
import numpy as np
from scipy import sparse
from core import csc_model




def network(d,a):
    N,E=d['buses'],d['lines'];u,v=a['edges'].T
    incidence=np.zeros((E,N));incidence[np.arange(E),u]=1;incidence[np.arange(E),v]=-1
    core=incidence[:,1:];wb=a['susceptance'][:,None]*core
    shift=np.linalg.solve((core.T@wb).T,wb.T).T
    line=shift@core.T;den=1-np.diag(line)
    if np.any(den<1e-9):raise ValueError('Islanding line outage')
    lodf=line/den[None,:];np.fill_diagonal(lodf,-1)
    return incidence,shift,line,lodf


def structure(d,a):
    n,g,k=d['buses'],d['generators'],d['offer_blocks'];_,_,_,lodf=network(d,a)
    fingerprints=np.c_[a['bus'],a['pmin'],a['pmax'],a['ramp_up'],a['ramp_down'],a['min_up'],a['min_down'],a['on_cost'],a['start_cost'],a['marginal']]
    return dict(unique_unit_specifications=len(np.unique(fingerprints,axis=0))==g,
                distinct_bid_curves=len(np.unique(a['marginal'],axis=0))==g,
                positive_physical_bid_widths=bool(np.all(a['width']>0) and np.allclose(a['width'].sum(axis=1),a['pmax']-a['pmin'])),
                convex_costs=bool(np.all(np.diff(a['marginal'],axis=1)>0)),distinct_up_down_restrictions=bool(np.any(a['min_up']>1) and np.any(a['min_up']==1) and np.any(a['ramp_up']!=a['ramp_down'])),
                all_single_line_outages_connected=bool(np.isfinite(lodf).all()),positive_reserves_and_demands=bool(np.all(a['reserve']>0) and np.all(a['demand']>0)),
                no_initial_policy_or_dispatch=not any(x in a for x in ('start','schedule','dispatch','basis')))


def matrix(d,a):
    h,g,n,e,k=(d[name] for name in ('hours','generators','buses','lines','offer_blocks'))
    counter=0
    def block(shape):
        nonlocal counter
        count=int(np.prod(shape));ids=np.arange(counter,counter+count,dtype='int32').reshape(shape);counter+=count;return ids
    unit={s:block((h,g)) for s in ('on','up','down','reserve','generation')}
    x,z,w,r,y=unit.values();bid=block((h,g,k));theta=block((h,n));f=block((h,e));V=counter
    ids=dict(unit,bid=bid,angle=theta,flow=f)
    lb=np.zeros(V);ub=np.full(V,1e100);vt=np.full(V,b'C',dtype='S1');cost=np.zeros(V)
    for arr in (x,z,w):ub[arr]=1;vt[arr]=b'B'
    ub[z[0]]=0;ub[w[0]]=0;ub[bid]=a['width'];ub[y]=a['pmax'];ub[r]=a['pmax']
    lb[theta]=-1e100;lb[theta[:,0]]=0;ub[theta[:,0]]=0
    lb[f]=-a['normal'];ub[f]=a['normal']
    cost[x]=a['on_cost'];cost[z]=a['start_cost'];cost[bid]=a['marginal']
    mats=[];rhs=[];sense=[]
    def row(size,direction,b,*terms):
        rr=[];cc=[];vv=[]
        for i,j,v in terms:
            i,j,v=np.broadcast_arrays(i,j,v);rr.append(i.ravel());cc.append(j.ravel());vv.append(v.ravel())
        mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(size,V)).tocsr();mat.eliminate_zeros()
        mats.append(mat);rhs.append(np.broadcast_to(b,(size,)));sense.append(np.full(size,direction,dtype='S1'))
    U=np.arange(h*g,dtype='int32').reshape(h,g);hours=np.arange(h,dtype='int32');gens=np.arange(g,dtype='int32')
    row(h*g,b'=',0,(U,y,1),(U,x,-a['pmin']),(U[:,:,None],bid,-1))
    row(h,b'>',a['reserve'],(hours[:,None],r,1))
    R=U[1:]-g
    row((h-1)*g,b'=',0,(R,x[1:],1),(R,x[:-1],-1),(R,z[1:],-1),(R,w[1:],1))
    for direction,rate in ((1,a['ramp_up']),(-1,a['ramp_down'])):
        row((h-1)*g,b'<',np.tile(rate,h-1),(R,y[1:],direction),(R,y[:-1],-direction))
    cap=a['pmax'];ru=a['ramp_up'];rd=a['ramp_down']
    multi=a['min_up']>1
    for select,start,stop in ((multi,cap-ru,cap-rd),(~multi,cap-ru,np.maximum(ru-rd,0)),(~multi,np.maximum(rd-ru,0),cap-rd)):
        gg=np.flatnonzero(select);size=(h-1)*len(gg)
        if not size:continue
        p=np.arange(size,dtype='int32').reshape(h-1,len(gg))
        row(size,b'<',0,(p,y[:-1,gg],1),(p,r[:-1,gg],1),(p,x[:-1,gg],-cap[gg]),(p,z[:-1,gg],start[gg]),(p,w[1:,gg],stop[gg]))
    row(g,b'<',0,(gens,y[-1],1),(gens,r[-1],1),(gens,x[-1],-cap),(gens,z[-1],cap-ru))
    time=np.arange(h,dtype='int32')[:,None]
    for duration,is_up in ((a['min_up'],True),(a['min_down'],False)):
        parts=[]
        for j in range(int(duration.max())):
            gg=np.flatnonzero(duration>j)
            if len(gg) and j<h:parts.append((U[j:,gg],z[:h-j,gg],1))
        if is_up:parts.append((U,x,-1))
        else:parts.append((U,x[np.maximum(0,time-duration),gens],1))
        row(h*g,b'<',0 if is_up else 1,*parts)
    u,v=a['edges'].T;bus=a['bus'];lineids=np.arange(h*e,dtype='int32').reshape(h,e)
    row(h*e,b'=',0,(lineids,f,1),(lineids,theta[:,u],-a['susceptance']),(lineids,theta[:,v],a['susceptance']))
    busrow=np.arange(h*n,dtype='int32').reshape(h,n)
    row(h*n,b'=',a['demand'].ravel(),(busrow[:,bus],y,1),(busrow[:,u],f,-1),(busrow[:,v],f,1))
    _,_,_,lodf=network(d,a);monitor,outage=np.where(~np.eye(e,dtype=bool));C=len(monitor)
    rr=np.arange(h*C,dtype='int32').reshape(h,C);limits=np.tile(a['emergency'][monitor],h)
    for sign in (1,-1):
        row(h*C,b'<',limits,(rr,f[:,monitor],sign),(rr,f[:,outage],sign*lodf[monitor,outage]))
    return sparse.vstack(mats,format='csr'),cost,np.concatenate(sense),np.concatenate(rhs),vt,lb,ub,ids


def build(env,d,a):
    A,c,s,b,vt,lb,ub,ids=matrix(d,a)
    m=csc_model(env,A,c,s,b,vt,lb=lb,ub=ub)
    return m,None,lambda u:{name:u[index] for name,index in ids.items()}


def verify(d,a,s):
    bad=dict(passed=False);H,G,N,E,K=(d[x] for x in ('hours','generators','buses','lines','offer_blocks'))
    shape={x:(H,G) for x in ('on','up','down','reserve','generation')};shape.update(bid=(H,G,K),angle=(H,N),flow=(H,E))
    if any(key not in s or np.shape(s[key])!=size or not np.isfinite(s[key]).all() for key,size in shape.items()):return bad
    x,z,w,r,y,bid,angle,f=(np.asarray(s[key]) for key in shape);tol=5e-5
    if any(np.any((q< -tol)|(q>1+tol)|(np.abs(q-np.rint(q))>1e-5)) for q in (x,z,w)):return bad
    if np.any(z[0]>tol) or np.any(w[0]>tol) or np.max(np.abs(x[1:]-x[:-1]-z[1:]+w[1:]),initial=0)>tol:return bad
    if np.any(r< -tol) or np.any(r.sum(axis=1)<a['reserve']-tol) or np.any(bid< -tol) or np.any(bid>a['width']+tol):return bad
    if np.any(np.abs(y-a['pmin']*x-bid.sum(axis=2))>tol):return bad
    delta=np.diff(y,axis=0)
    if np.any(delta>a['ramp_up']+tol) or np.any(-delta>a['ramp_down']+tol):return bad
    cap=a['pmax'];ru=a['ramp_up'];rd=a['ramp_down'];up=a['min_up'];down=a['min_down']
    g=np.arange(G)
    for t in range(H):
        for length,on in ((up,True),(down,False)):
            nstarts=np.zeros(G)
            for lag in range(min(t+1,int(length.max()))):nstarts+=np.where(length>lag,z[t-lag],0)
            allowed=x[t] if on else 1-x[np.maximum(0,t-length),g]
            if np.any(nstarts>allowed+tol):return bad
        stop=w[t+1] if t+1<H else np.zeros(G)
        if t+1==H:ceiling=cap*x[t]-(cap-ru)*z[t]
        else:
            m1=cap*x[t]-(cap-ru)*z[t]-np.where(up>1,cap-rd,np.maximum(ru-rd,0))*stop
            m2=cap*x[t]-(cap-rd)*stop-np.maximum(rd-ru,0)*z[t]
            ceiling=np.where(up>1,m1,np.minimum(m1,m2))
        if np.any(y[t]+r[t]>ceiling+tol):return bad
    inc,shift,_,lodf=network(d,a)
    inj=np.stack([np.bincount(a['bus'],weights=y[t],minlength=N)-a['demand'][t] for t in range(H)])
    if (np.any(abs(inj.sum(axis=1))>tol) or np.any(abs(angle[:,0])>tol) or
            np.any(abs(f-inj[:,1:]@shift.T)>tol) or np.any(abs(f-angle@inc.T*a['susceptance'])>tol) or np.any(abs(f)>a['normal']+tol)):return bad
    for c in range(E):
        post=f+f[:,c,None]*lodf[:,c]
        if np.any(abs(post)>a['emergency']+tol):return bad
    obj=float(x.ravel()@np.tile(a['on_cost'],H)+z.ravel()@np.tile(a['start_cost'],H)+(bid*a['marginal']).sum())
    return dict(passed=True,objective=obj,hours=H,physical_units=G,line_outages=E,post_outage_flow_checks=H*E*(E-1),startups=int(np.rint(z).sum()))
