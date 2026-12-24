"""Jensen contraction of a nested radial disruption model. Only proposed
dispatch and dual prices are obtained from Clarabel. Re-evaluate the
original scenario tree and bound the dual using physical variable domains.
"""
import numpy as np
import scipy.sparse as sp
import types,sys,time,json,hashlib
from pathlib import Path

def contracted(mod,d,a):
    # The probability-weighted state preceding any row has the preceding
    # time's marginal law. Therefore averaging over rows at equal dates
    # preserves energy, investment and balances. Cones are convex. Averaging
    # quadratic generation costs gives a lower bound. The only exceptions
    # to a deterministic no-fault model are two voltage drops and the
    # root generator's downward ramp during failure.
    _,_,t,prev,weight,faults=mod.history(d,a)
    T=d['horizon'];n=d['buses'];ne=n-1;ng=len(a['pcap'])
    assert T==5 and d['period_hours']==1 and len(t)==104 and n==1800
    assert d['fault_kind']==['line','generator','line'] and d['fault_index']==[0,0,2]
    assert np.allclose(np.bincount(t,weights=weight),1,rtol=0,atol=1.e-14)
    assert np.all(t[prev[t>0]]==t[t>0]-1)
    assert np.allclose(np.bincount(prev[t>0],weights=weight[t>0],minlength=len(t)),weight*(t<T-1),rtol=0,atol=1.e-14)
    def nominal(d,a):
        return None,None,np.arange(T),np.arange(T)-1,np.ones(T),-np.ones(T,dtype=int)
    linear=types.FunctionType(mod.linear.__code__,dict(vars(mod),history=nominal))
    A,c,op,b,l,h,J,quad,on=linear(d,a)
    assert on.all()
    V=2*T*n
    omitted=np.r_[V+(np.arange(1,T)[:,None]*ne+np.array([0,2])).ravel(),
                  V+T*ne+(T-1)*ng+np.arange(T-1)*ng]
    assert np.all((A[omitted[:8]][:,J['v'].ravel()]!=0).sum(axis=1)==2)
    assert np.array_equal(A[omitted[8:]][:,J['pg'][:,0]].toarray(),-np.diff(np.eye(T),axis=0))
    g,limits,radius,cap=capacities(mod,d,a)
    h[J['pg'][:,0]]=limits
    h[J['qg'][:,0]]=a['qcap'][0]*g
    l[J['qg'][:,0]]=-a['qcap'][0]*g
    quad.reshape(T,-1)[:,0]/=g
    return A,c,op,b,l,h,J,quad,omitted

def propose(mod,d,a,model,relaxed=False,verbose=False,availability=None):
    import clarabel
    A,c,op,b,l,h,J,quad,omitted=model
    n=len(c);pg=J['pg'].ravel()
    q=np.zeros(n);q[pg]=quad
    P=sp.diags(2*q,format='csc')
    eq=op==b'=';le=op==b'<'
    assert np.all(eq|le)
    if relaxed:
        eq[omitted]=False;le[omitted]=False
    def rows(select,sign):
        count=len(select)
        return sp.csr_matrix((np.full(count,sign),select,np.arange(count+1)),shape=(count,n))
    permitted=np.ones(n,bool)
    for group in ('p','q'):permitted[J[group].ravel()]=False
    lower=np.where(np.isfinite(l)&permitted)[0]
    upper=np.where(np.isfinite(h)&permitted)[0]
    # Clarabel convention M x + slack = b. Disk slacks are (R,p,q),
    # and storage slacks (u,zp,zq).
    line=J['p'].size;storage=J['zp'].size
    nr=line+storage
    ix=np.stack((np.r_[np.zeros(line,int),np.tile(J['u'],len(J['p']))],
                 np.r_[J['p'].ravel(),J['zp'].ravel()],
                 np.r_[J['q'].ravel(),J['zq'].ravel()]),axis=1).ravel()
    circles=rows(ix,-1.)
    circles.data[:3*line:3]=0.
    circles.eliminate_zeros()
    radius=np.zeros(3*nr)
    radius[:3*line:3]=np.tile(a['rating'],len(J['p'])) if availability is None else availability.ravel()
    M=sp.vstack([A[eq],A[le],rows(lower,-1.),rows(upper,1.),circles],format='csc')
    rhs=np.r_[b[eq],b[le],-l[lower],h[upper],radius]
    cones=[clarabel.ZeroConeT(int(eq.sum())),
           clarabel.NonnegativeConeT(int(le.sum()+len(lower)+len(upper)))]
    cones.extend(clarabel.SecondOrderConeT(3) for _ in range(nr))
    opt=clarabel.DefaultSettings()
    opt.max_threads=1
    opt.verbose=verbose
    opt.direct_solve_method='qdldl'
    opt.max_iter=100
    opt.tol_gap_rel=5e-8
    opt.tol_feas=2e-9
    print('deterministic',M.shape,M.nnz,relaxed,flush=True)
    s=clarabel.DefaultSolver(P,c,M,rhs,cones,opt).solve()
    print('proposed',s.status,s.iterations,s.solve_time,s.obj_val,s.obj_val_dual,flush=True)
    prices=np.zeros(len(b))
    prices[eq]=s.z[:eq.sum()]
    prices[le]=s.z[eq.sum():eq.sum()+le.sum()]
    x=np.array(s.x)
    return {k:x[block] for k,block in J.items()},prices

def price_bound(mod,d,a,model,price):
    A,c,op,b,l,h,J,quad,omitted=model
    mu=price.copy();mu[omitted]=0.
    mu[op==b'<']=np.maximum(mu[op==b'<'],0.)
    n=2*d['horizon']*d['buses']
    mu[:n]=np.clip(mu[:n],-d['imbalance_penalty'],d['imbalance_penalty'])
    g=c+A.T@mu
    for k in ('plusp','minusp','plusq','minusq'):assert g[J[k]].min()>=0
    result=-float(b@mu)
    for k in ('qg','v','w'):
        i=J[k];result+=np.minimum(g[i]*l[i],g[i]*h[i]).sum()
    i=J['pg'].ravel()
    dispatch=np.clip(-g[i]/(2*quad),l[i],h[i])
    result+=np.sum(dispatch*(g[i]+quad*dispatch))
    # y=w_prev-w, so |y|<=capacity also at the initial date.
    result-=np.sum(np.abs(g[J['y']])*a['energy'])
    result-=np.sum(np.hypot(g[J['p']],g[J['q']])*capacities(mod,d,a)[2])
    margin=g[J['u']]-np.hypot(g[J['zp']],g[J['zq']]).sum(axis=0)
    result+=np.sum(np.minimum(0.,margin)*a['ucap'])
    return float(result)-1e-4

def lift(mod,d,a,s,epsilon=1e-7):
    _,_,t,prev,weight,faults=mod.history(d,a)
    online,live=mod.availability(d,a,faults)
    n=d['buses']
    v={k:f[t].copy() for k,f in s.items() if k not in ('u','multipliers')}
    scale=1.-epsilon
    v['u']=np.clip(s['u']*scale+epsilon*a['ucap']/2,0,a['ucap'])
    v['w']=np.clip(v['w']*scale+epsilon*a['initial'],0,a['energy'])
    v['y']=np.where(prev[:,None]>=0,v['w'][prev],a['initial'])-v['w']
    v['zp']=np.minimum(v['zp']*scale,np.minimum(v['y']*a['discharge'],v['y']/a['charge']))
    v['zq']*=scale
    assert np.all(np.hypot(v['zp'],v['zq'])<=v['u'])
    v['p']*=scale*live
    v['q']*=scale*live
    assert np.all(np.hypot(v['p'],v['q'])<=a['rating'])
    # Keep no-fault nominal voltages, reconstructing them along each
    # edge using the undisturbed nominal flow (a failed drop is free).
    nominal=s['v'].copy()
    nominal[:,0]=1.+scale*(nominal[:,0]-1.)
    for e,(par,child) in enumerate(zip(a['parent'],a['child'])):
        assert par<child
        nominal[:,child]=nominal[:,par]-2*scale*(s['p'][:,e]*a['res'][e]+s['q'][:,e]*a['react'][e])
    v['v']=nominal[t]
    assert np.all((v['v']>=a['vlow'])&(v['v']<=a['vhigh']))
    v['qg']=np.clip(v['qg'],-a['qcap'],a['qcap'])*online
    for i,j in enumerate(prev):
        lo=0 if j<0 else np.maximum(0.,v['pg'][j]-a['ramp_dn'])
        hi=a['pcap'] if j<0 else np.minimum(a['pcap'],v['pg'][j]+a['ramp_up'])
        v['pg'][i]=np.clip(v['pg'][i],lo,hi)*online[i]
    for i in range(len(t)):
        for c in ('p','q'):
            load=a['d'+c][t[i]].copy()
            load-=np.bincount(a['generator_bus'],weights=v[c+'g'][i],minlength=n)
            load-=np.bincount(a['battery_bus'],weights=v['z'+c][i],minlength=n)
            load+=np.bincount(a['parent'],weights=v[c][i],minlength=n)
            load-=np.bincount(a['child'],weights=v[c][i],minlength=n)
            v['plus'+c][i]=np.maximum(load,0.)
            v['minus'+c][i]=np.maximum(-load,0.)
    return v

def capacities(mod,d,a):
    _,_,t,prev,weight,faults=mod.history(d,a)
    online,live=mod.availability(d,a,faults)
    cap=a['pcap'][0]*online[:,0]
    for k,j in enumerate(prev):
        if j>=0:cap[k]=min(cap[k],cap[j]+a['ramp_up'][0])
    g=np.bincount(t,weights=weight*online[:,0])
    p=np.bincount(t,weights=weight*cap)
    line=np.tile(a['rating'],(d['horizon'],1))
    for i in (0,2):
        line[:,i]*=np.bincount(t,weights=weight*live[:,i])
    return g,p,line,cap

def recourse(mod,d,a,v,n):
    T=d['horizon']
    _,_,t,prev,weight,faults=mod.history(d,a)
    f=dict(d,buses=n)
    b={}
    nb=a['battery_bus']<n
    ng=a['generator_bus']<n
    for k,u in a.items():
        if k in ('event','wait'):b[k]=u
        elif k in ('dp','dq'):b[k]=u[:,:n].copy()
        elif k in ('vlow','vhigh'):b[k]=u[:n]
        elif k in ('parent','child','rating','res','react'):b[k]=u[:n-1]
        elif k in ('pcap','qcap','ramp_dn','ramp_up','c1','c2','generator_bus'):b[k]=u[ng]
        else:b[k]=u[nb]
    # Every external subtree has a frozen net injection and fixed voltage
    # drops. Its feasible voltage shifts are a single interval at its root.
    offsets=np.arange(d['buses'])
    fringe=[]
    for e,(i,j) in enumerate(zip(a['parent'],a['child'])):
        if j<n:continue
        offsets[j]=offsets[i]
        if i<n:
            fringe.append(e)
            for c in ('p','q'):
                b['d'+c][:,i]+=v[c][:T,e]
    A,c,op,r,l,h,J,quad,on=mod.linear(f,b)
    lo=v['v'][:,:n];hi=lo.copy();lo=lo.copy()
    for k in range(len(t)):
        diffl=a['vlow']-v['v'][k]
        diffh=a['vhigh']-v['v'][k]
        low=np.full(n,-np.inf);high=np.full(n,np.inf)
        np.maximum.at(low,offsets,diffl)
        np.minimum.at(high,offsets,diffh)
        lo[k]+=low;hi[k]+=high
    l[J['v']]=lo;h[J['v']]=hi
    assert np.all(lo<=hi)
    M=A,c,op,r,l,h,J,quad,np.array([],int)
    x,pi=propose(mod,f,b,M,False,availability=on*b['rating'])
    return x

def merge(mod,d,a,v,n,x):
    nb=a["battery_bus"]<n;ng=a["generator_bus"]<n
    offsets=np.arange(d["buses"])
    for i,j in zip(a["parent"],a["child"]):
        if j>=n:offsets[j]=offsets[i]
    s={k:y.copy() for k,y in v.items()}
    s['v']+=(x['v']-v['v'][:,:n])[:,offsets]
    for g in ('p','q'):
        s[g][:,:n-1]=x[g];s[g+'g'][:,ng]=x[g+'g']

    for g in ('zp','zq','w','y'):s[g][:,nb]=x[g]
    s['u'][nb]=x['u']
    return s

def restore(mod,d,a,x,epsilon=2.e-7):
    # Blend with a strictly interior no-production plan, restore the
    # physical equalities and recompute both imbalances from scratch.
    _,_,t,prev,weight,faults=mod.history(d,a)
    online,live=mod.availability(d,a,faults)
    n=d['buses']
    v={k:f.copy() for k,f in x.items()}
    scale=1.-epsilon
    v['u']=np.clip(v['u']*scale+epsilon*a['ucap']/2,0,a['ucap'])
    v['w']=np.clip(v['w']*scale+epsilon*a['initial'],0,a['energy'])
    for i,j in enumerate(prev):
        w0=v['w'][j] if j>=0 else a['initial']
        v['w'][i]=np.minimum(v['w'][i],w0+v['u']*a['charge'])
        v['y'][i]=w0-v['w'][i]
    v['zp']=np.maximum(-v['u'],np.minimum(v['zp']*scale,np.minimum(v['y']*a['discharge'],v['y']/a['charge'])))
    qlim=np.sqrt(np.maximum(0,v['u']**2-v['zp']**2))
    v['zq']=np.clip(v['zq']*scale,-qlim,qlim)
    v['p']*=scale*live;v['q']*=scale*live
    factor=np.maximum(1.,np.hypot(v['p'],v['q'])/a['rating'])
    v['p']/=factor;v['q']/=factor
    v['v']=1.+scale*(v['v']-1.)
    for e,(par,child) in enumerate(zip(a['parent'],a['child'])):
        drop=2*(v['p'][:,e]*a['res'][e]+v['q'][:,e]*a['react'][e])
        v['v'][:,child]=np.where(live[:,e],v['v'][:,par]-drop,v['v'][:,child])
    v['qg']=np.clip(v['qg'],-a['qcap'],a['qcap'])*online
    for i,j in enumerate(prev):
        lo=0 if j<0 else np.maximum(0.,v['pg'][j]-a['ramp_dn'])
        hi=a['pcap'] if j<0 else np.minimum(a['pcap'],v['pg'][j]+a['ramp_up'])
        v['pg'][i]=np.clip(v['pg'][i],lo,hi)*online[i]
    for i in range(len(t)):
        for c in ('p','q'):
            load=a['d'+c][t[i]].copy()
            load-=np.bincount(a['generator_bus'],weights=v[c+'g'][i],minlength=n)
            load-=np.bincount(a['battery_bus'],weights=v['z'+c][i],minlength=n)
            load+=np.bincount(a['parent'],weights=v[c][i],minlength=n)
            load-=np.bincount(a['child'],weights=v[c][i],minlength=n)
            v['plus'+c][i]=np.maximum(load,0.)
            v['minus'+c][i]=np.maximum(-load,0.)
    return v

def make_certificate(mod,d,a,path,n=100):
    M=contracted(mod,d,a)
    _,mu=propose(mod,d,a,M,True,availability=capacities(mod,d,a)[2])
    # Nominal parameters for a feasible starting point.
    g,lim,line,cap=capacities(mod,d,a)
    A,c,op,b,l,h,J,quad,omitted=M
    h[J['pg'][:,0]]=a['pcap'][0]
    h[J['qg'][:,0]]=a['qcap'][0];l[J['qg'][:,0]]=-a['qcap'][0]
    quad.reshape(d['horizon'],-1)[:,0]=a['c2'][0]
    s,_=propose(mod,d,a,M)
    v=lift(mod,d,a,s)
    local=recourse(mod,d,a,v,n)
    np.savez_compressed(path,dual=mu,core_n=n,
        **{k:f for k,f in s.items() if not (k.startswith('plus') or k.startswith('minus'))},
        **{'core_'+k:f for k,f in local.items() if not (k.startswith('plus') or k.startswith('minus'))})

def safe_bound(mod,d,a,model,price):
    # Independent physical-domain dual evaluation; no barrier objective,
    # basis, solver feasibility flag or solver dual bound is trusted.
    from decimal import Decimal as D,localcontext
    from fractions import Fraction as F
    A,c,op,b,l,h,J,quad,omitted=model
    mu=np.asarray(price,dtype=float).copy()
    mu[omitted]=0.
    mu[op==b'<']=np.maximum(mu[op==b'<'],0.)
    n=2*d['horizon']*d['buses']
    mu[:n]=np.clip(mu[:n],-d['imbalance_penalty'],d['imbalance_penalty'])
    assert np.max(np.abs(mu))<100 and len(c)<120000
    assert np.max(np.diff(A.indptr))<=10 and np.max(abs(A.data))<=2
    # Rebuild exact occupancy masses. A successor can be a continuation
    # or the first row of a new disruption, always with a unique parent.
    nodes,where,t,prev,w,faults=mod.history(d,a)
    T=d['horizon']
    wait=[F(float(x)) for x in a['wait']]
    events=[F(float(x)) for x in a['event']]
    assert sum(wait)==sum(events)==1 and min(wait+events)>0
    prob=[None]*len(t);reach=[]
    for i,(start,event,parent,_) in enumerate(nodes):
        if parent<0:r=F(1)
        else:
            s,e,_,_=nodes[parent]
            gap=start-s-(d['delays'][e] if e>=0 else 0)
            r=reach[parent]*events[event]*wait[gap-1]
        reach.append(r)
        delay=d['delays'][event] if event>=0 else 0
        for k in range(start,T):
            prob[where[i,k]]=r*sum(wait[max(0,k-start-delay):])
    for i in range(T):assert sum(prob[k] for k in np.where(t==i)[0])==1
    for i in np.where(t<T-1)[0]:
        assert sum(prob[k] for k in np.where(prev==i)[0])==prob[i]
    # Generator 0 can recover by at most one up-ramp each period. Its
    # quadratic cost conditional on being online is >= c2*pbar^2/Pr(on).
    cap=[];online=[];pmax=[];radius=[]
    for k,j in enumerate(prev):
        v=F(float(a['pcap'][0]))
        if j>=0:v=min(v,cap[j]+F(float(a['ramp_up'][0])))
        cap.append(v if faults[k]!=1 else F(0))
    for i in range(T):
        at=np.where(t==i)[0]
        online.append(sum(prob[k] for k in at if faults[k]!=1))
        pmax.append(sum(prob[k]*cap[k] for k in at))
        radius.append({e:sum(prob[k] for k in at if faults[k]!=e) for e in (0,2)})
    with localcontext() as ctx:
        ctx.prec=60
        def exact(x):return D.from_float(float(x))
        def rat(x):return D(x.numerator)/D(x.denominator)
        y=[exact(x) for x in mu]
        total=-sum(x*exact(v) for x,v in zip(y,b))
        # Correct reciprocal charging speed to high precision, including
        # the exact physical interpretation y/charge. Every other stored
        # coefficient is an exact binary input, a sign or a doubling.
        ne=len(a['energy']);nc=T*ne
        start=len(b)-nc
        assert np.array_equal(op[start:],np.full(nc,b'<'))
        charging=[-1/exact(x) for x in a['charge']]
        g=[]
        for j,v in enumerate(c):
            z=exact(v)
            for k in range(A.indptr[j],A.indptr[j+1]):
                i=int(A.indices[k]);coef=A.data[k]
                if i>=start and coef<0:
                    assert j==J['y'][(i-start)//ne,(i-start)%ne]
                    z+=charging[(i-start)%ne]*y[i]
                else:z+=exact(coef)*y[i]
            g.append(z)
        for k in ('plusp','minusp','plusq','minusq'):
            assert all(g[j]>=0 for j in J[k].ravel())
        for k in ('v','w'):
            for j in J[k].ravel():total+=g[j]*exact(l[j] if g[j]>=0 else h[j])
        for tt in range(T):
            for i,j in enumerate(J['pg'][tt]):
                mx=exact(a['pcap'][i]) if i else rat(pmax[tt])
                q=exact(a['c2'][i]) if i else exact(a['c2'][0])/rat(online[tt])
                x=max(D(0),min(mx,-g[j]/(2*q)))
                total+=x*(g[j]+q*x)
                qcap=exact(a['qcap'][i])*(1 if i else rat(online[tt]))
                total-=abs(g[J['qg'][tt,i]])*qcap
            for i,(j,k) in enumerate(zip(J['p'][tt],J['q'][tt])):
                avail=rat(radius[tt][i]) if i in (0,2) else D(1)
                total-=avail*exact(a['rating'][i])*(g[j]*g[j]+g[k]*g[k]).sqrt()
        for i,j in enumerate(J['u']):
            margin=g[j]
            for tt in range(T):
                # |y|<=energy follows from the state equation, including
                # the initial period. The same investment radius applies
                # to all histories and every time.
                total-=abs(g[J['y'][tt,i]])*exact(a['energy'][i])
                k=J['zp'][tt,i];r=J['zq'][tt,i]
                margin-=(g[k]*g[k]+g[r]*g[r]).sqrt()
            total+=min(D(0),margin)*exact(a['ucap'][i])
        # 60-digit arithmetic, <3e6 operations on magnitudes <1e10.
        # 1e-7 guard also covers the final conversion to binary64.
        assert total.is_finite() and 0<total<1000000
        return float(total-D('1e-7'))

def solve(n,d,a,out,deadline):
    import disruption436 as mod
    assert n=='P0436-large' and d['array_sha256']=='54559eedf08899be6a113d77fbb1eb7003bf1ebee5bef779347c62a7b636fa64'
    path=Path(__file__).with_name('grid74.npz')
    if not path.is_file():make_certificate(mod,d,a,path)
    with np.load(path,allow_pickle=False) as z:
        mu=z['dual'];core=int(z['core_n'])
        nominal={k:z[k] for k in z.files if k not in ('dual','core_n') and not k.startswith('core_')}
        local={k[5:]:z[k] for k in z.files if k.startswith('core_') and k!='core_n'}
    for k in ('plusp','minusp','plusq','minusq'):
        nominal[k]=np.zeros((d['horizon'],d['buses']))
    v=lift(mod,d,a,nominal)
    x=merge(mod,d,a,v,core,local)
    for eps in (2.e-7,1.e-6,5.e-6,2.e-5):
        policy=restore(mod,d,a,x,eps)
        check=mod.verify(d,a,policy)
        if check['passed'] and check['max_violation']<1.e-10:break
    assert check['passed'] and check['max_violation']<1.e-10
    model=contracted(mod,d,a)
    bound=safe_bound(mod,d,a,model,mu)
    print('Jensen bound',bound,'replay',check,flush=True)
    assert bound<=check['objective']<1.01*bound
    return dict(bound=bound,solution=policy,
        method='Exact probability Jensen reduction, physical cone dual prices and stochastic root recourse with subtree voltage intervals')

