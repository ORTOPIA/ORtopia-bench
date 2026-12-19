"""Sparse Newton calibration and physically indexed controls for a single SC-ACOPF network."""
import base64
import math
import os
import time
import zlib
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import spsolve


def power_arrays(data):
    raw=data['raw']; n=len(raw['buses']);sbase=data['system']['sbase']
    buses=list(map(str,range(1,n+1)))
    if set(raw['buses'])!=set(buses) or data['system']['reference_bus']!=1:raise ValueError('Unexpected bus coordinates')
    generators=sorted(raw['generators'],key=lambda k:raw['generators'][k]['I'])
    if [raw['generators'][k]['I'] for k in generators]!=list(range(1,n+1)):raise ValueError('One physical generator per bus required')
    families=[('line','lines'),('transformer','transformers')];edge=[];edge_names=[]
    for kind,fam in families:
        for key in sorted(raw[fam],key=lambda name:(raw[fam][name]['I'],raw[fam][name]['J'],name)):
            e=raw[fam][key]
            line=kind=='line';ad=1/complex(e['R'] if line else e['R12'],e['X'] if line else e['X12'])
            tap=1. if line else e['WINDV1']/e['WINDV2'];phase=0. if line else math.radians(e['ANG1'])
            charging=e['B']/2 if line else 0.
            edge.append([e['I']-1,e['J']-1,ad.real,ad.imag,tap,phase,charging,0. if line else e['MAG1'],0. if line else e['MAG2']])
            edge_names.append((kind,key))
    A=np.array(edge);i,j=A[:,:2].astype(np.int32).T
    events=[None,*sorted(raw['contingencies'])]
    ei={pair:k for k,pair in enumerate(edge_names)};gi={k:p for p,k in enumerate(generators)};out=[]
    for key in events:
        if key is None:out.append((-1,-1));continue
        e=raw['contingencies'][key];pair=(e['type'],e['equipment'])
        out.append((-1,gi[pair[1]]) if pair[0]=='generator' else (ei[pair],-1))
    if len(set(out))!=len(out) or len(out)!=2*n+2:raise ValueError('Every physical component must have a unique outage')
    loads=np.zeros((2,n));shunts=np.zeros((2,n))
    for rows,fields,arr in ((raw['loads'],('PL','QL'),loads),(raw['fixed_shunts'],('GL','BL'),shunts)):
        for rec in rows:
            if rec['STATUS']:arr[:,rec['I']-1]+=np.array([rec[k] for k in fields])/sbase
    alpha=np.array([raw['inl'][k]['R'] for k in generators])
    return dict(n=n,I=i,J=j,G=A[:,2],B=A[:,3],tap=A[:,4],phase=A[:,5],charge=A[:,6],magG=A[:,7],magB=A[:,8],
                alpha=alpha,events=events,out=out,generators=generators,edges=edge_names,loads=loads,fixed=shunts,base=sbase)


def branch_power(a,v,theta,lost=-1,independent=False):
    i,j=a['I'],a['J'];g,b=a['G'],a['B'];t=a['tap'];mag=a['magG']+1j*a['magB'];ch=a['charge'];phase=a['phase']
    if independent:
        u=v*np.exp(1j*theta);tap=t*np.exp(1j*phase);y=g+1j*b
        from_i=(y/t**2+mag+1j*ch)*u[i]-y/np.conj(tap)*u[j]
        to_j=(y+1j*ch)*u[j]-y/tap*u[i]
        source=u[i]*np.conj(from_i);dest=u[j]*np.conj(to_j)
        p,q,r,s=source.real.copy(),source.imag.copy(),dest.real.copy(),dest.imag.copy()
    else:
        ph=theta[i]-theta[j]-phase
        c=v[i]*v[j]*np.cos(ph)/t;si=v[i]*v[j]*np.sin(ph)/t
        p=(g/t**2+a['magG'])*v[i]**2-g*c-b*si;q=-(b/t**2+a['magB']+ch)*v[i]**2+b*c-g*si
        r=g*v[j]**2-g*c+b*si;s=-(b+ch)*v[j]**2+b*c+g*si
    if lost>=0:
        for z in (p,q,r,s):z[lost]=0.
    n=a['n']
    return (np.bincount(i,p,minlength=n)+np.bincount(j,r,minlength=n),
            np.bincount(i,q,minlength=n)+np.bincount(j,s,minlength=n),p,q,r,s)


def active_root(a,v,start,basep,edge_lost,gen_lost):
    n=a['n'];i,j=a['I'],a['J'];alpha=a['alpha'].copy()
    reference=basep.copy();total_load=a['loads'][0]+a['fixed'][0]*v**2
    if gen_lost>=0:alpha[gen_lost]=0.;reference[gen_lost]=0.
    delta=(basep.sum()-reference.sum())/alpha.sum()
    angles=start.copy()
    def residual(ph,reg):
        p,*_=branch_power(a,v,ph,edge_lost)
        return reference+alpha*reg-total_load-p
    ii=np.r_[i,i,j,j,np.arange(n)];jj=np.r_[i,j,i,j,np.full(n,-1)]
    keep=jj!=0;cc=jj[keep]-1;cc[cc<0]=n-1;rr=ii[keep]
    for iteration in range(50):
        rp=residual(angles,delta);error=np.max(np.abs(rp))
        if error<7e-13:return angles,delta,iteration
        ph=angles[i]-angles[j]-a['phase'];c=v[i]*v[j]*np.cos(ph)/a['tap'];s=v[i]*v[j]*np.sin(ph)/a['tap']
        da=a['G']*s-a['B']*c;db=a['G']*s+a['B']*c
        if edge_lost>=0:da[edge_lost]=db[edge_lost]=0.
        vals=np.r_[-da,da,-db,db,alpha][keep]
        jac=sparse.csc_matrix((vals,(rr,cc)),shape=(n,n));step=spsolve(jac,-rp)
        rate=1.
        while rate>=2**-20:
            test=angles.copy();test[1:]+=rate*step[:-1];trial=delta+rate*step[-1]
            if np.max(np.abs(residual(test,trial)))<error:
                angles=test;delta=trial;break
            rate*=.5
        else:raise ValueError(('Active balance line search',edge_lost,gen_lost,error))
    raise ValueError(('No AC balance root',edge_lost,gen_lost,error))


def core439(data):
    a=power_arrays(data);n=a['n'];count=len(a['out'])
    v=1+.003*np.sin(2*np.pi*np.arange(n)/n+.4);start=.018*np.sin(2*np.pi*np.arange(n)/n)
    basep=branch_power(a,v,start)[0]+a['loads'][0]+a['fixed'][0]*v**2
    theta=np.empty((count,n));delta=np.zeros(count);qneed=np.empty_like(theta)
    base_rating=None;emergency=np.zeros(len(a['I']));iteration=0
    for k,(e,g) in enumerate(a['out']):
        if k:
            theta[k],delta[k],runs=active_root(a,v,start,basep,e,g);iteration=max(iteration,runs)
        else:theta[k]=start
        _,netq,p,q,r,s=branch_power(a,v,theta[k],e)
        qneed[k]=a['loads'][1]-a['fixed'][1]*v**2+netq
        rated=np.maximum(np.hypot(p,q)/np.where(a['charge']!=0,v[a['I']],1),np.hypot(r,s)/np.where(a['charge']!=0,v[a['J']],1))
        if k==0:base_rating=rated
        else:emergency=np.maximum(emergency,rated)
    return a,v,theta,delta,basep,qneed,base_rating,emergency,iteration


def calibrate439(data,core,rng):
    a,v,theta,delta,p,q,normal,emergency,_=core
    raw=data['raw'];n=a['n'];sb=a['base']
    pstate=p+delta[:,None]*a['alpha'];qs=q.copy()
    b=np.zeros_like(q)
    for k,(edge,gen) in enumerate(a['out']):
        if gen>=0:
            b[k,gen]=q[k,gen]/v[gen]**2
            pstate[k,gen]=np.nan;qs[k,gen]=np.nan
    for i in range(n):
        bus=str(i+1);raw['buses'][bus].update(NVLO=v[i]-.025,NVHI=v[i]+.025,EVLO=v[i]-.035,EVHI=v[i]+.035)
        low=min(0.,b[:,i].min());high=max(0.,b[:,i].max());margin=max(.01,.12*max(abs(low),abs(high)))
        raw['switched_shunts'][bus]['B']=[float((low-margin)*sb),float((high+margin)*sb),0,0,0,0,0,0]
    for i,g in enumerate(a['generators']):
        vmin=np.nanmin(qs[:,i]);vmax=np.nanmax(qs[:,i]);margin=max(.04,.12*(vmax-vmin),.1*max(abs(vmin),abs(vmax)))
        util=rng.uniform(.84,.93)
        if np.nanmin(pstate[:,i])<=0 or np.nanmax(pstate[:,i])>=3.5:raise ValueError('Reference generation outside frozen cost support')
        raw['generators'][g].update(PB=0.,PT=float(np.nanmax(pstate[:,i])/util*sb),
                                    QB=float((min(0.,vmin)-margin)*sb),QT=float((max(0.,vmax)+margin)*sb))
    for j,(kind,key) in enumerate(a['edges']):
        rec=raw['lines' if kind=='line' else 'transformers'][key];f1,f2=('RATEA','RATEC') if kind=='line' else ('RATA1','RATC1')
        if min(normal[j],emergency[j])<=.003:raise ValueError('Negligible branch workload')
        lo=normal[j]/rng.uniform(.80,.92);hi=max(emergency[j]/rng.uniform(.84,.93),lo*1.02)
        rec[f1],rec[f2]=float(lo*sb),float(hi*sb)


def bounds439(data,a):
    r=data['raw'];n=a['n'];bmin=[];bmax=[];normal=[];emergency=[]
    for i in range(n):
        z=r['switched_shunts'][str(i+1)];lower=upper=0.
        if z['STAT']:
            for c,x in zip(z['N'],z['B']):
                if c*x==0:break
                lower+=min(0.,c*x/a['base']);upper+=max(0.,c*x/a['base'])
        bmin.append(lower);bmax.append(upper)
    for kind,key in a['edges']:
        f=r['lines' if kind=='line' else 'transformers'][key];cols=('RATEA','RATEC') if kind=='line' else ('RATA1','RATC1')
        normal.append(f[cols[0]]/a['base']);emergency.append(f[cols[1]]/a['base'])
    pg,qg,xc,yc=[],[],[],[]
    for g in a['generators']:
        z=r['generators'][g];pg.append([z['PB'],z['PT']]);qg.append([z['QB'],z['QT']])
        tid=r['cost']['dispatch'][g]['DSPTBL'];arr=r['cost']['cost_tables'][r['cost']['dispatch_tables'][tid]['CTBL']]
        xc.append(arr['X']);yc.append(arr['Y'])
    vl=np.array([[r['buses'][str(i+1)][f] for f in ('NVLO','NVHI','EVLO','EVHI')] for i in range(n)])
    return dict(bmin=np.array(bmin),bmax=np.array(bmax),p=np.array(pg)/a['base'],q=np.array(qg)/a['base'],
                voltage=vl,normal=normal,emergency=emergency,x=np.array(xc)/a['base'],y=np.array(yc))


def packed(x):
    arr=np.ascontiguousarray(x,dtype='<f8')
    return dict(shape=list(arr.shape),encoding='f64le_zlib_base64',data=base64.b64encode(zlib.compress(arr.tobytes(),6)).decode('ascii'))


def unpacked(x,shapes):
    if isinstance(x,dict):
        shape=tuple(x.get('shape',[]))
        if shape not in shapes or x.get('encoding')!='f64le_zlib_base64' or not isinstance(x.get('data'),str):raise ValueError('Invalid array encoding or shape')
        length=math.prod(shape)*8
        if len(x['data'])>2*length+4096:raise ValueError('Encoded array exceeds its declared size')
        decoder=zlib.decompressobj();raw=decoder.decompress(base64.b64decode(x['data'],validate=True),length+1)
        if len(raw)!=length or not decoder.eof or decoder.unused_data:raise ValueError('Incomplete or trailing packed state')
        arr=np.frombuffer(raw,dtype='<f8').reshape(shape)
    else:
        arr=np.asarray(x)
        if arr.dtype.kind not in 'fiu' or arr.shape not in shapes:raise ValueError('Invalid array dimensions or data')
        arr=arr.astype(float,copy=False)
    if not np.isfinite(arr).all():raise ValueError('Nonfinite physical array')
    return arr


def sizes439(n):
    k=2*n+1;c=k+1;d=n+1;T=d+(n+1)*(d-1)+n*d;p=q=2*n*n
    variables=c*(19*n+2*n+4*d+1)+4*T+4*n+k
    eq=4*T+(6*n+d+1)*c+3*n+1
    return dict(variables=variables,constraints=eq+2*T+2*(p+q))


def reactive_limits(a,bd,v,need):
    n=a['n'];C=len(a['out']);qlow=np.broadcast_to(bd['q'][:,0],(C,n)).copy();qhigh=np.broadcast_to(bd['q'][:,1],(C,n)).copy()
    for k,(_,g) in enumerate(a['out']):
        if g>=0:qlow[k,g]=qhigh[k,g]=0.
    bmin=np.maximum(bd['bmin'],(need-qhigh)/v**2);bmax=np.minimum(bd['bmax'],(need-qlow)/v**2)
    return qlow,qhigh,bmin,bmax


def reference439(core):
    a,v,theta,delta,p,need,*_=core
    b=np.zeros_like(need)
    for k,(_,g) in enumerate(a['out']):
        if g>=0:b[k,g]=need[k,g]/v[g]**2
    return dict(decision_values=dict(encoding='physical_ac_controls_v1',voltage=packed(v),angle=packed(theta),
                base_generation=packed(p),regulation=packed(delta),shunt=packed(b),reactive_generation=packed(need-b*v**2)))


def solve439(data,core=None,time_limit=3600.):
    import gurobipy as gp
    begin=time.monotonic();deadline=min(begin+float(time_limit),float(os.getenv('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    if core is None:core=core439(data)
    a,v,theta,delta,p,need,_,_,_=core
    bd=bounds439(data,a);n=a['n'];C=len(a['out']);N=n*C
    qlo,qhi,blo,bhi=reactive_limits(a,bd,v,need)
    if np.max(blo-bhi)>1e-10:raise ValueError('No feasible reactive dispatch at calibrated state')
    # With the original complex AC state fixed, a change in base real
    # generation at a bus creates exactly that much base active imbalance.
    # Its minimum penalty must exceed any possible fuel saving at that bus.
    # The zero-imbalance seed also meets all post-contingency balances.
    slopes=np.diff(bd['y'],axis=1)/np.diff(bd['x'],axis=1)
    minpen=min(data['penalty']['table']['PViolCost'])*a['base']*data['penalty']['delta']
    if np.max(abs(slopes))>=minpen or (np.diff(slopes,axis=1)<0).any():raise ValueError('Fixed-state economic dispatch dominance is unavailable')
    prices=np.array([np.interp(z,x,y) for z,x,y in zip(p,bd['x'],bd['y'])])
    # Keep every physical b and q in the same native model, including the
    # unique q=0 at the outaged unit. Gurobi's zero-cost reactive solutions
    # tie under the original primary objective. The DC approximation is never
    # used; all injection rows were obtained from the actual complex AC flows.
    idx=np.arange(N,dtype=np.int32);cols=np.arange(2*N+1,dtype=np.int32);values=np.r_[np.tile(v**2,C),np.ones(N)]
    rows=np.r_[idx,idx];rhs=need.ravel();zeros=np.zeros(2*N);lb=np.r_[np.tile(bd['bmin'],C),qlo.ravel()];ub=np.r_[np.tile(bd['bmax'],C),qhi.ravel()]
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=2*N,numconstrs=N,obj= zeros,lb=lb,ub=ub,sense=np.full(N,b'='),rhs=rhs,constr_csc=(values,rows,cols)) as m:
            m.ObjCon=float(prices.sum());m.Params.TimeLimit=max(.001,deadline-time.monotonic());m.optimize()
            if not m.SolCount:raise ValueError('No native AC reactive control incumbent')
            xx=np.asarray(m.getAttr('X')).reshape(2,C,n)
            native=dict(variables=m.NumVars,constraints=m.NumConstrs,status=m.Status,objective=m.ObjVal,runtime_seconds=m.Runtime)
    result=dict(status='feasible',objective_value=float(prices.sum()),best_bound=float(bd['y'].min(axis=1).sum()),
                decision_values=dict(encoding='physical_ac_controls_v1',voltage=packed(v),angle=packed(theta),base_generation=packed(p),regulation=packed(delta),shunt=packed(xx[0]),reactive_generation=packed(xx[1])),
                solver_metadata=dict(optimizer_model=native,full_source_model=sizes439(n),native_scope='Original bus reactive balance, generator and shunt limits after fixing the common calibrated AC states. The exact finite-cost base dispatch on this face follows from the original imbalance prices.',globally_optimal=False))
    return result


def check439(data,candidate):
    """Recompute every original polar AC flow, signed response, bound and penalty."""
    try:
        a=power_arrays(data);n=a['n'];C=len(a['out']);E=len(a['I']);bd=bounds439(data,a)
        s=candidate.get('decision_values',candidate.get('variables',{}))
        if s.get('encoding')!='physical_ac_controls_v1':raise ValueError('Missing physical AC control fields')
        v=unpacked(s['voltage'],[(n,),(C,n)]);v=np.broadcast_to(v,(C,n));th=unpacked(s['angle'],[(C,n)])
        p0=unpacked(s['base_generation'],[(n,)]);delta=unpacked(s['regulation'],[(C,)]);b=unpacked(s['shunt'],[(C,n)])
        qset=unpacked(s['reactive_generation'],[(C,n)]) if 'reactive_generation' in s else None
        busseg=unpacked(s['bus_penalty_segments'],[(C,n,4,3)]) if 'bus_penalty_segments' in s else None
        branchseg=unpacked(s['branch_penalty_segments'],[(C,E,3)]) if 'branch_penalty_segments' in s else None
        weights=unpacked(s['cost_weights'],[(n,3)]) if 'cost_weights' in s else None
        errors={}
        def le(family,score):
            arr=np.asarray(score)
            if not np.isfinite(arr).all():raise ValueError('Nonfinite '+family)
            errors[family]=max(errors.get(family,0.),float(arr.max(initial=0.)))
        def eq(name,first,second):le(name,abs(first-second)/np.maximum(1.,np.maximum(abs(first),abs(second))))
        eq('base_reference_angle',th[0,0],0.)
        le('shunt_limits',np.maximum(bd['bmin']-b,b-bd['bmax']))
        le('base_generator_limits',np.maximum(bd['p'][:,0]-p0,p0-bd['p'][:,1]))
        if weights is None:
            costs=np.array([np.interp(z,x,y) for z,x,y in zip(p0,bd['x'],bd['y'])])
        else:
            le('cost_weight_domain',-weights);eq('cost_simplex',weights.sum(1),1.)
            eq('cost_interpolation',(weights*bd['x']).sum(1),p0);costs=(weights*bd['y']).sum(1)
        table=data['penalty']['table'];sb=a['base']
        def penalty(k,minimum,provided,labels,caps=None):
            # One segment triple per sign or branch. Positive/negative bus
            # slacks may be submitted simultaneously; only their difference
            # enters the corresponding signed balance.
            lo=np.array([[float(x)/sb for x in table[ch+'ViolMax']] for ch in labels])
            price=np.array([table[ch+'ViolCost'] for ch in labels])*sb
            if provided is None:
                z0=np.minimum(minimum,lo[:,0]);z1=np.minimum(np.maximum(0.,minimum-z0),lo[:,1]);z2=np.maximum(0.,minimum-z0-z1)
                amounts=np.stack([z0,z1,z2],axis=-1)
            else:
                amounts=provided;le('penalty_segment_lower',-amounts);le('penalty_segment_upper',amounts[...,:2]-lo[:,:2])
            return amounts.sum(-1),float(np.sum(amounts*price))
        pen=[];max_p=0.;max_q=0.;rating_max=0.
        for k,(e,g) in enumerate(a['out']):
            z,angles=v[k],th[k];vl=bd['voltage'][:,:2] if not k else bd['voltage'][:,2:]
            le('voltage_limits',np.maximum(vl[:,0]-z,z-vl[:,1]))
            acp,acq,po,qo,pd,qd=branch_power(a,z,angles,e,independent=True)
            pg=p0.copy() if not k else np.clip(p0+a['alpha']*delta[k],bd['p'][:,0],bd['p'][:,1])
            if g>=0:pg[g]=0.
            qrequired=a['loads'][1]-(a['fixed'][1]+b[k])*z**2+acq
            if qset is None:
                q=np.clip(qrequired,bd['q'][:,0],bd['q'][:,1])
                if k:q=np.where(v[0]-z>1e-9,bd['q'][:,1],np.where(v[0]-z< -1e-9,bd['q'][:,0],q))
                if g>=0:q[g]=0.
            else:q=qset[k]
            online=np.ones(n,dtype=bool)
            if g>=0:
                online[g]=False;eq('outaged_generator',q[g],0.)
            le('reactive_generator_limits',np.maximum(bd['q'][online,0]-q[online],q[online]-bd['q'][online,1]))
            if k:
                dv=(v[0]-z)[online];qg=q[online];qmin,qmax=bd['q'][online].T
                # Signed response disjunction is equivalent to clipping q+dv
                # to its original generator bound interval.
                eq('voltage_reactive_response',qg,np.clip(qg+dv,qmin,qmax))
            rp=pg-a['loads'][0]-a['fixed'][0]*z**2-acp;rq=q-qrequired
            max_p=max(max_p,float(np.max(abs(rp))));max_q=max(max_q,float(np.max(abs(rq))))
            minimum=np.maximum(np.stack([rp,-rp,rq,-rq],axis=1),0.)
            zs,c1=penalty(k,minimum,None if busseg is None else busseg[k],['P','P','Q','Q'])
            eq('active_bus_balance',rp,zs[:,0]-zs[:,1]);eq('reactive_bus_balance',rq,zs[:,2]-zs[:,3])
            rated=np.asarray(bd['normal'] if not k else bd['emergency']);lo=np.where(a['charge']!=0,z[a['I']],1);hi=np.where(a['charge']!=0,z[a['J']],1)
            required=np.maximum.reduce([np.hypot(po,qo)-rated*lo,np.hypot(pd,qd)-rated*hi,np.zeros(E)])
            if e>=0:required[e]=0.
            rating_max=max(rating_max,float(required.max()))
            zz,c2=penalty(k,required[:,None],None if branchseg is None else branchseg[k,:,None,:],['S'])
            if e>=0 and branchseg is not None:
                c2-=float(branchseg[k,e]@np.asarray(table['SViolCost'])*sb)
            le('thermal_ratings',required-zz[:,0]);pen.append(c1+c2)
        mix=float(data['penalty']['delta']);objective=float(costs.sum()+mix*pen[0]+(1-mix)*np.mean(pen[1:]))
        if candidate.get('objective_value') is not None:eq('objective',float(candidate['objective_value']),objective)
        worst=max(errors.values(),default=0.)
        return dict(passed=worst<=1e-7,check_completed=True,method='complex_AC_replay_of_all_physical_outages_with_signed_generator_responses',max_violation=worst,
                    residuals=errors,objective_recomputed=objective,maximum_absolute_active_imbalance=max_p,
                    maximum_absolute_reactive_imbalance=max_q,maximum_thermal_overload=rating_max,**sizes439(n))
    except (KeyError,TypeError,ValueError,OverflowError,zlib.error) as exc:
        return dict(passed=False,check_completed=True,method='complex_AC_replay_of_all_physical_outages',error=str(exc))
