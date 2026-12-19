"""Original three-phase commuter train trajectories on a continuous service calendar."""
import math
import numpy as np
import base64
import zlib


def pack(values):
    a=np.ascontiguousarray(values,dtype='<f8')
    return dict(encoding='f64le_zlib_base64',shape=list(a.shape),data=base64.b64encode(zlib.compress(a.tobytes(),6)).decode('ascii'))


def numeric(obj,shape,constant=False):
    if constant and type(obj) in (int,float) and math.isfinite(obj):return np.broadcast_to(float(obj),shape)
    if isinstance(obj,dict):
        if obj.get('shape')!=list(shape) or obj.get('encoding')!='f64le_zlib_base64':raise ValueError('Malformed train controls')
        dec=zlib.decompressobj();raw=dec.decompress(base64.b64decode(obj['data'],validate=True),8*math.prod(shape)+1)
        if not dec.eof or dec.unused_data:raise ValueError('Malformed compressed train controls')
        a=np.frombuffer(raw,'<f8').reshape(shape)
    else:a=np.asarray(obj,dtype=float)
    if a.shape!=shape or not np.isfinite(a).all():raise ValueError('Incomplete train control family')
    return a


def controls(data):
    d=data['completed_model'];T=sum(sum(c.values()) for c in d['directions']);J=len(d['durations']);du=np.asarray(d['durations']);L=np.asarray(d['lengths'])
    maxv=L/(du-20);minv=L/(du-19)
    if 2*20>du.min() or np.any(maxv>np.asarray(d['speed_limits'])+1e-10) or max(maxv/19)>min(d['acceleration_limit'],d['deceleration_limit']):raise ValueError('Neither switching-clock box nor speed limits certified')
    return 2*T*J


def dimensions(data):
    d=data['completed_model'];J=len(d['durations']);moving=set(d['moving_sections'])
    q=sum(1 for i in range(J) if (k:=i if i in moving else i+1)<J and not (i not in moving and k in moving))
    pairs=sum((n:=sum(dir.values()))*(n-1) for dir in d['directions'])
    return dict(variables_lower_bound=3*q*pairs+2*J*sum(sum(c.values()) for c in d['directions']),constraints_lower_bound=14*q*pairs)


def arrays(data,sub):
    m=data['completed_model'];n=sum(sum(c.values()) for c in m['directions']);J=len(m['durations']);z=sub['decision_values']
    if z['encoding']!='three_phase_train_calendar_v1':raise ValueError('Unexpected scheduling protocol')
    ts=numeric(z['origin_departure'],(n,));types=numeric(z['through'],(n,));a=numeric(z['acceleration_seconds'],(n,J));b=numeric(z['braking_seconds'],(n,J))
    v=numeric(z.get('station_speed',0),(n,J+1),True);du=np.asarray(m['durations']);L=np.asarray(m['lengths']);den=2*du-a-b
    if np.min(den)<=0:raise ValueError('Nonpositive physical duration')
    vc=(2*L-v[:,:-1]*a-v[:,1:]*b)/den
    if 'cruise_speed' in z:vc=numeric(z['cruise_speed'],(n,J))
    acc=np.divide(vc-v[:,:-1],a,out=np.zeros_like(vc),where=a!=0);brake=np.divide(v[:,1:]-vc,b,out=np.zeros_like(vc),where=b!=0)
    if 'acceleration' in z:acc=numeric(z['acceleration'],(n,J))
    if 'deceleration' in z:brake=numeric(z['deceleration'],(n,J))
    return ts,types,a,b,v,vc,acc,brake


def check(data,sub):
    try:
        m=data['completed_model'];ts,types,a,b,v,vc,acc,brake=arrays(data,sub);du=np.asarray(m['durations']);off=np.r_[0,np.cumsum(du)];J=len(du)
        n=len(ts);bound=off[-1]+(n+1)*m['hmax'];speed=np.asarray(m['speed_limits']);V=np.maximum.reduce((v[:,:-1],vc,v[:,1:]));worst=0.
        def record(value):
            nonlocal worst
            worst=max(worst,float(np.max(value,initial=0.)))
        for x in (ts,a,b,types):record(abs(x-np.rint(x)))
        record(-types);record(types-1);record(-ts);record(ts+off[-1]-bound);record(-a);record(-b);record(a+b-du)
        record(-v);record(-vc);record(v[:,:-1]-speed);record(v[:,1:]-speed);record(vc-speed);record(abs(v[:,0]));record(abs(v[:,-1]))
        record(-acc);record(acc-m['acceleration_limit']);record(brake);record(-m['deceleration_limit']-brake)
        record(abs(vc-v[:,:-1]-acc*a));record(abs(v[:,1:]-vc-brake*b))
        distance=(v[:,:-1]+vc)*a/2+vc*(du-a-b)+(vc+v[:,1:])*b/2;record(abs(distance-m['lengths']))
        moving=set(m['moving_sections']);start=0;candidate_hits=0
        for c in m['directions']:
            N=sum(c.values());idx=start+np.argsort(ts[start:start+N],kind='stable');t=ts[idx];typ=types[idx];gap=np.diff(t);nn=np.arange(N)
            record(abs(typ.sum()-c['through']));record(m['hmin']-gap);record(gap-m['hmax'])
            nxt=np.r_[typ[1:],0]+np.r_[typ[2:],0,0][:N];record(np.where(typ==0,abs(nxt-(nn<N-1)),nxt-1))
            for s in range(J):
                if s not in moving:record(du[s]+m['delta']-gap)
                sp=s if s in moving else s+1
                if sp>=J or (s not in moving and sp in moving):continue
                lo=off[sp+1]-off[s+1];hi=off[sp+1]-off[s]
                # Hard running times imply identical station offsets. For every
                # follower the most restrictive earlier train in the overlap
                # interval is the one with the latest admissible departure.
                adj=np.minimum(nn-1,np.searchsorted(t,t-lo,side='right')-1);ds=t-t[np.maximum(adj,0)]
                vin=v[idx,s];cr=vc[idx,s];end=v[idx,s+1]
                flags=(vin<=cr,vin==cr,vin>=cr,cr<=end,cr==end,cr>=end)
                active=np.logical_or.reduce([flags[i-1]&flags[j-1] for i,j in [(1,4),(3,6),(2,5),(1,5),(2,6),(1,6)]])
                valid=(adj>=0)&(ds<=hi)&active;candidate_hits+=int(valid.sum());record((V[idx,s]/m['emergency_braking']+m['delta']+lo-ds)[valid])
            start+=N
        obj=float(ts.sum()+n*off[-1])
        if 'objective_value' in sub:
            x=float(sub['objective_value'])
            if not math.isfinite(x):raise ValueError('Nonfinite objective')
            record(abs(x-obj))
        return dict(passed=worst<=1e-6,maximum_violation=worst,objective_recomputed=obj,train_runs=n,phase_controls=2*a.size,
                    exact_dominating_overlap_checks=candidate_hits,source_model=dimensions(data))
    except (ValueError,KeyError,TypeError,IndexError,OverflowError,zlib.error) as exc:return dict(passed=False,violation=str(exc))


def solve(data,limit=3600):
    import time
    started=time.monotonic();d=data['completed_model'];du=np.asarray(d['durations']);L=np.asarray(d['lengths']);J=len(du)
    head=math.ceil(max(d['hmin'],du.max()+d['delta']+np.max(L/(du-20))/d['emergency_braking']))
    if head>d['hmax']:raise ValueError('Unsafe initial headway')
    starts=[];types=[]
    for c in d['directions']:
        n=sum(c.values())
        if not c['through']<=c['common']<=c['through']+1:raise ValueError('Use the source sequence search for nonalternating service proportions')
        pattern=np.arange(n)%2
        if n%2:pattern=1-pattern;pattern[-1]=0
        if pattern.sum()!=c['through']:raise ValueError('No calibrated alternating schedule')
        starts.extend((np.arange(n)*head).tolist());types.extend(pattern.tolist())
    n=len(starts);phase=np.full((n,J),20.)
    z=dict(encoding='three_phase_train_calendar_v1',origin_departure=pack(starts),through=pack(types),acceleration_seconds=pack(phase),braking_seconds=pack(phase),station_speed=0)
    obj=float(sum(starts)+n*du.sum());sol=dict(status='feasible_not_proven_optimal',objective_value=obj,best_bound=None,decision_values=z,
             algorithm='Original constructive safe headway, alternating commuter service types and exact three-phase speed trajectories.')
    sol['validation']=check(data,sol)
    if not sol['validation']['passed'] or time.monotonic()-started>limit:raise ValueError(sol['validation'])
    return sol
