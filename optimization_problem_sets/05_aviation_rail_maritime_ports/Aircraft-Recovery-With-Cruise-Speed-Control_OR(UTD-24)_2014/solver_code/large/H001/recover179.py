"""Integrated commercial aircraft exchanges, schedules, speeds and common emissions cap."""
import numpy as np
from scipy import sparse
from core import csc_model




def baseline(a):
    from math import fsum
    t=a['origin_type'];ii=np.arange(len(t));v=a['original_speed'][ii,t];c=a['coeff'][ii,t]
    return fsum(a['distance']*(c[:,0]*v*v+c[:,1]*v+c[:,2]/v**2+c[:,3]/v**3))


def indices(d):
    T=d['groups']*d['tails_per_group'];L=(d['stages']+1)*T
    return T,L,np.minimum(np.arange(L)//T+1,d['stages'])*T+np.arange(L)%T


def structure(d,a):
    T,L,nxt=indices(d);u=a['left'];v=a['right'];orig=a['origin_type'];seats=a['seats']
    options=(seats[orig[v]]<=a['passengers'][nxt[u]])&(seats[orig[u]]<=a['passengers'][nxt[v]])
    return dict(different_aircraft_types_can_exchange=bool(options.any() and np.all(orig[u]!=orig[v])),
                true_cruise_interval=bool(np.all(a['upper_speed']>a['original_speed'])),
                multiple_delay_costs=bool(np.ptp(a['delay_weight'])>1),
                native_speed_and_emissions_tradeoff=bool(d['allowed_increment_fraction']>0 and np.ptp(a['coeff'][:,0,0])>0 and d['carbon_price']>0),
                distinct_pair_costs=bool(np.ptp(a['swap_cost'])>0),real_commercial_rotation=bool(d['stages']>=2 and np.all(a['distance'][:-T]>0)))


def build(env,d,a):
    import gurobipy as gp
    T,L,nxt=indices(d);F=d['fleet_types'];u=a['left'];v=a['right'];E=len(u);orig=a['origin_type'];ix=np.arange(L)
    total=0
    def alloc(*shape):
        nonlocal total
        size=int(np.prod(shape));res=np.arange(total,total+size,dtype=np.int32).reshape(shape);total+=size;return res
    z=alloc(L,F);x=alloc(E);sw=alloc(L);e=alloc(L,F);vel=alloc(L,F);inv=alloc(L,F)
    sq=alloc(L,F);isq=alloc(L,F);cube=alloc(L,F);D=alloc(L);arg=alloc(L)
    obj=np.zeros(total);lb=np.zeros(total);ub=np.full(total,np.inf);kind=np.full(total,b'C')
    kind[z]=kind[x]=b'B';ub[z]=(a['seats'][None,:]<=a['passengers'][:,None]);ub[x]=ub[sw]=1
    lb[z[:T, :][np.arange(T),orig[:T]]]=1
    lo=a['original_speed'];hi=a['upper_speed'];dist=a['distance'];nc=a['noncruise'];cap=a['delay_cap']
    dep=a['depart'];turn=a['turnaround'];arr=a['scheduled']
    ub[e]=cap[:,None];ub[vel]=hi;ub[inv]=1/lo;ub[sq]=hi**2;ub[isq]=1/lo**2;ub[cube]=1/lo**3
    lb[arg]=dep-arr;ub[arg]=dep-arr+cap+(dist[:,None]/lo+nc).max(axis=1);ub[D]=np.maximum(0.,ub[arg])
    coef=a['coeff']*dist[:,None,None];fuelvars=(sq,vel,isq,cube);price=d['fuel_price']+d['carbon_price']*d['carbon_factor']
    for h,vv in enumerate(fuelvars):obj[vv]=price*coef[:,:,h]
    obj[D]=a['delay_weight'];obj[x]=a['swap_cost'].sum(axis=1)
    rr=[];cc=[];vv=[];rhs=[];sense=[];rows=0
    def block(shape,sg=b'<',bound=0):
        nonlocal rows
        shape=(shape,) if isinstance(shape,(int,np.integer)) else shape
        n=int(np.prod(shape));ids=np.arange(rows,rows+n,dtype=np.int32).reshape(shape);rows+=n
        sense.append(np.full(n,sg));rhs.append(np.broadcast_to(bound,shape).ravel().astype(float,copy=False));return ids
    def put(r,c,co=1.):
        r,c,vc=np.broadcast_arrays(r,c,co)
        rr.append(r.ravel().astype(np.int32,copy=False));cc.append(c.ravel().astype(np.int32,copy=False));vv.append(vc.ravel().astype(float,copy=False))
    f=block(L,b'=',1);put(f[:,None],z)
    f=block(L,b'=');put(f,sw);put(f[u],x,-1);put(f[v],x,-1)
    f=block(T,b'<',1);put(f[ix%T],sw)
    f=block(L,b'=',dep-arr);put(f,arg);put(f[:,None],e,-1);put(f[:,None],inv,-dist[:,None]);put(f[:,None],z,-nc)
    # Passenger spill has positive cost and only an upper bound in the printed
    # model; its optimal completion is zero with ineligible type choices above.
    f=block(1,b'<',baseline(a)*(1+d['allowed_increment_fraction']))
    for h,var in enumerate(fuelvars):put(f,var,coef[:,:,h])
    for portion,sg in ((lo,-1),(hi,1)):
        f=block((L,F));put(f,vel,sg);put(f,z,-sg*portion)
    for var,maximum in ((inv,1/lo),(e,cap[:,None])):
        f=block((L,F));put(f,var);put(f,z,-maximum)
    for sign in (-1,1):
        f=block((L-T,F));put(f,z[nxt[:-T]],sign);put(f,z[:-T],-sign);put(f,sw[:-T,None],-1)
    l,fleet=np.nonzero(np.arange(F)[None,:]!=orig[:,None])
    f=block(len(l));put(f,z[l,fleet],dep[l]+turn[l]+nc[l,fleet]);put(f,e[l,fleet])
    put(f,inv[l,fleet],dist[l]);put(f,z[nxt[l],fleet],-dep[nxt[l]]);put(f,e[nxt[l],fleet],-1)
    # Every source partner turnaround inequality is retained even when its
    # corresponding exchange is not selected.
    for left,other in ((ix,ix),(u,v),(v,u)):
        fleet=orig[other];succ=nxt[left];relax=arr[other]+cap[other]+turn[other]
        f=block(len(left),bound=relax)
        put(f,z[other,fleet],dep[other]+turn[other]+nc[other,fleet]);put(f,e[other,fleet])
        put(f,inv[other,fleet],dist[other]);put(f,z[succ,fleet],relax-dep[succ]);put(f,e[succ,fleet],-1)
    for left,other in ((u,v),(v,u)):
        f=block(E);put(f,x);put(f,z[nxt[left],orig[other]],-1)
    matrix=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(rows,total))
    rr.clear();cc.clear();vv.clear()
    model=csc_model(env,matrix,obj,np.concatenate(sense),np.concatenate(rhs),kind,ub,lb=lb)
    del matrix
    model.ObjCon=-price*baseline(a);model.Params.NonConvex=2
    model.Params.Method=1;model.Params.NodeMethod=1;model.Params.Aggregate=0
    model.Params.FeasibilityTol=1e-8;model.Params.IntFeasTol=1e-8
    variables=model.getVars()
    def vector(ids):return gp.MVar.fromlist([variables[int(j)] for j in ids.ravel()])
    for start in range(0,L,1024):
        part=slice(start,start+1024);va=vector(vel[part]);iv=vector(inv[part]);ii=vector(isq[part])
        model.addConstr(va*iv==vector(z[part]))
        model.addConstr(vector(sq[part])==va*va)
        model.addConstr(ii==iv*iv)
        model.addConstr(vector(cube[part])==ii*iv)
    for j in range(L):model.addGenConstrMax(variables[D[j]],[variables[arg[j]]],constant=0.)
    def read(point):
        err=max(np.abs(point[var]-np.rint(point[var])).max(initial=0.) for var in (z,x))
        return dict(assigned=np.argmax(point[z],axis=1),swaps=np.flatnonzero(point[x]>.5),velocity=point[vel],
                    dep_delay=point[e],integer_error=np.array([err]))
    return model,None,read


def verify(d,stored,s):
    a=dict(stored) if hasattr(stored,'files') else stored
    T,L,nxt=indices(d);F=d['fleet_types'];ix=np.arange(L)
    invalid = dict(passed=False,objective=0.)
    required = {'assigned':(L,), 'velocity':(L,F), 'dep_delay':(L,F)}
    optional = {'integer_error':(1,), 'spill':(L,), 'cruise_time':(L,F),
                'prescribed_delay':(L,)}
    if any(name not in s or s[name].shape!=shape for name,shape in required.items()):
        return invalid
    if any(name in s and s[name].shape!=shape for name,shape in optional.items()):
        return invalid
    if any(x.dtype.kind not in "iuf" or not np.isfinite(x).all() for x in s.values()):
        return invalid
    typ=s['assigned'];chosen=s.get('swaps')
    if (typ.dtype.kind not in 'iu' or np.any((typ<0)|(typ>=F))
          or chosen is None or chosen.ndim!=1 or (chosen.size and chosen.dtype.kind not in 'iu')
          or np.any((chosen<0)|(chosen>=len(a['left']))) or len(np.unique(chosen))!=chosen.size):
        return invalid
    typ=typ.astype(np.intp,copy=False);chosen=chosen.astype(np.intp,copy=False)
    v=s['velocity'].astype(float,copy=False);delay=s['dep_delay'].astype(float,copy=False)
    spill=s['spill'].astype(float,copy=False) if 'spill' in s else np.zeros(L)
    peak=float(s['integer_error'][0]) if 'integer_error' in s else 0.
    if peak<0:return invalid
    def bad(x):
        nonlocal peak
        peak=max(peak,float(np.max(x,initial=0.)))
    selected=(np.arange(F)[None,:]==typ[:,None]);orig=a['origin_type'];bad(typ[:T]!=orig[:T])
    # The prescribed scalar is independent of each fleet-indexed departure delay.
    if 'prescribed_delay' in s:
        bad(np.abs(s['prescribed_delay'].astype(float)-a['prescribed']))
    bad(-spill);bad(spill+a['seats'][typ]-a['passengers'])
    bad(-delay);bad(delay-selected*a['delay_cap'][:,None]);bad(selected*a['original_speed']-v);bad(v-selected*a['upper_speed'])
    speed=v[ix,typ]
    if np.any(speed<=0):return dict(passed=False,objective=0.)
    # v*t = distance*z leaves unassigned times free, subject to the same
    # turnaround and arrival constraints. The compact legacy form selects zero.
    if 'cruise_time' in s:
        elapsed=s['cruise_time'].astype(float,copy=False)
        bad(-elapsed)
        bad(np.abs(v*elapsed-a['distance'][:,None]*selected))
    else:
        elapsed=np.zeros_like(v);elapsed[ix,typ]=a['distance']/speed
    s1=a['left'];s2=a['right'];counts=np.bincount(np.r_[s1[chosen],s2[chosen]],minlength=L)
    bad(counts-1);bad(counts.reshape(-1,T).sum(axis=0)-1);bad((typ!=typ[nxt]).astype(int)-counts)
    bad(typ[nxt[s1[chosen]]]!=orig[s2[chosen]]);bad(typ[nxt[s2[chosen]]]!=orig[s1[chosen]])
    depart=a['depart'];arr=a['scheduled'];nc=a['noncruise'];turn=a['turnaround'];cap=a['delay_cap']
    for l,k in ((ix,ix),(s1,s2),(s2,s1)):
        f=orig[k];n=nxt[l];LHS=depart[n]*selected[n,f]+delay[n,f]+(arr[k]+cap[k]+turn[k])*(~selected[n,f])
        RHS=(depart[k]+turn[k]+nc[k,f])*selected[k,f]+delay[k,f]+elapsed[k,f];bad(RHS-LHS)
    l,f=np.nonzero(np.arange(F)[None,:]!=orig[:,None]);n=nxt[l]
    bad((depart[l]+turn[l]+nc[l,f])*selected[l,f]+delay[l,f]+elapsed[l,f]-depart[n]*selected[n,f]-delay[n,f])
    c=a['coeff'][ix,typ];fuel=np.sum(a['distance']*(c[:,0]*speed**2+c[:,1]*speed+c[:,2]/speed**2+c[:,3]/speed**3))
    base=baseline(a);bad(d['carbon_factor']*(fuel-base-base*d['allowed_increment_fraction']))
    late=np.maximum(0.,depart-arr+delay.sum(axis=1)+elapsed.sum(axis=1)+nc[ix,typ])
    value=a['delay_weight']@late+(d['fuel_price']+d['carbon_price']*d['carbon_factor'])*(fuel-base)+a['swap_cost'][chosen].sum()+a['spill_cost']@spill
    return dict(passed=bool(peak<2e-5 and np.isfinite(value)),objective=float(value),max_violation=peak)
