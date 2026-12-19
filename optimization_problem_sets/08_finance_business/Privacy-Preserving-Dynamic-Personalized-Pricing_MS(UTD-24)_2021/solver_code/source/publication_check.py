"""Run the independent mathematical verifier for a submitted certificate."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def check(instance_path, solution_path):
    with tempfile.TemporaryDirectory() as temp:
        report = Path(temp) / 'verification.json'
        run = subprocess.run(
            [sys.executable, '-B', str(Path(__file__).with_name('check_feasibility.py')),
             '--instance', str(Path(instance_path).resolve()), '--solution', str(Path(solution_path).resolve()),
             '--output', str(report)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
             encoding='utf-8', errors='replace', check=False)
        if report.is_file():
            result = json.loads(report.read_bytes())
            return {**result, 'passed': run.returncode == 0 and result.get('passed') is True}
        lines = run.stderr.strip().splitlines()
        return {'passed': False, 'error': lines[-1][:400] if lines else 'Verifier produced no report'}

def long_fields(c):
    if c['model_family']!='bernoulli_logit_scalar_price_independent' or c['schema']!='scalar_private_pricing_longitudinal' or c['d']!=1 or c['replications']!=1:raise ValueError('one scalar longitudinal pricing system required')
    if not (type(c['T']) is int and 2<=c['T']<=3000000 and 1<=c['T0']<c['T'] and c['rho']>=1 and c['gamma']>0 and 0<c['theta_true']<=1 and 1<=c['D_infinity']<=24):raise ValueError('invalid finite pricing primitives')
    cycle=c['business_context_cycle']
    if not cycle or len(cycle)>500 or any(type(x) not in (int,float) or not 0<=x<=1 or not float(x*8).is_integer() for x in cycle):raise ValueError('context cycle outside bounded original input family')
    if not (0<c['eps1'] and 0<c['eps2'] and 0<c['delta1']<1 and 0<c['delta2']<1):raise ValueError('invalid privacy primitives')

def pack_array(x,dtype):
    import base64,zlib,numpy as np
    return base64.b64encode(zlib.compress(np.asarray(x,dtype=dtype).tobytes(),4)).decode('ascii')

def unpack_array(s,dtype,count):
    import base64,zlib,numpy as np
    length=count*np.dtype(dtype).itemsize
    if not isinstance(s,str) or len(s)>length*2+256:raise ValueError('array encoding')
    stream=zlib.decompressobj();raw=stream.decompress(base64.b64decode(s,validate=True),length+1)
    if not stream.eof or stream.unused_data or stream.unconsumed_tail or len(raw)!=length:raise ValueError('array length')
    a=np.frombuffer(raw,dtype=dtype)
    if not np.isfinite(a).all():raise ValueError('nonfinite pricing state')
    return a

def release_system(ticks,noises,limit):
    import numpy as np
    import gurobipy as gp
    from scipy.sparse import coo_matrix
    n=len(noises);ends=np.arange(1,n+1,dtype='int32');parents=ends-(ends&-ends)
    prefix=np.r_[0,np.cumsum(ticks[:-1].astype('int64')**2)]
    rhs=(prefix[ends]-prefix[parents])/256+noises
    live=parents>0
    rows=np.r_[ends-1,ends[live]-1];cols=np.r_[ends-1,parents[live]-1]
    graph=coo_matrix((np.r_[np.ones(n),-np.ones(live.sum())],(rows,cols)),shape=(n,n)).tocsr()
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.start()
        with gp.Model(env=env) as model:
            model.Params.TimeLimit=limit;model.Params.Threads=1;model.Params.Method=1;model.Params.SoftMemLimit=2.6
            x=model.addMVar(n,lb=-gp.GRB.INFINITY);model.addMConstr(graph,x,'=',rhs)
            model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise ValueError('native PrivateCov system status '+str(model.Status))
            return x.X,{'variables':model.NumVars,'constraints':model.NumConstrs,'nonzeros':model.NumNZs,'status':'OPTIMAL','seconds':model.Runtime}

def long_run(c,identity,limit,calibrate,stream,logistic,logistic_units,fit_certificate,SCALE,box):
    import math,numpy as np
    from fractions import Fraction as F
    long_fields(c);T=c['T'];T0=c['T0'];cal=calibrate(c)
    tick=np.resize(np.array([8+int(8*x) for x in c['business_context_cycle']],dtype='int16'),T)
    means=np.array([logistic((v/16)*c['theta_true']) for v in range(17)])
    tapes={k:stream(c['random_seed'],k,1) for k in ('cov','explore','purchase','mle')}
    noise=np.fromiter((tapes['cov'].gauss(0,cal['sd_cov']) for _ in range(T-1)),float,count=T-1)
    releases,native=release_system(tick,noise,limit)
    draw=np.fromiter((tapes['purchase'].random() for _ in range(T)),float,count=T)
    sale=draw<means[tick]
    explore=[tapes['explore'].random() for _ in range(T0)]
    cache=c['rho'];theta=0.;start=T0;fits=[];left=np.empty(T-T0);n=start
    def segment(stop):
        ts=tick[start:stop]/16
        left[start-T0:stop-T0]=np.clip((1-c['gamma']*ts/math.sqrt(cache))*(1+np.exp(-theta*ts)),0,1)
    while n<T:
        eligible=np.flatnonzero(releases[max(n-1,0):]+c['rho']>2*cache) if len(fits)<c['D_infinity'] else []
        if not len(eligible):segment(T);break
        n+=int(eligible[0]);segment(n)
        cache=float(releases[n-1]+c['rho']);start=n
        counts=np.bincount(tick[:n],minlength=17);sold=np.bincount(tick[:n],weights=sale[:n].astype(int),minlength=17)
        stats={i/16:(int(counts[i]),int(sold[i])) for i in range(8,17) if counts[i]}
        w=tapes['mle'].gauss(0,cal['sd_mle']);ridge=cal['ridge_mle']
        def grad(t):return math.fsum(v*(cnt*logistic(v*t)-s) for v,(cnt,s) in stats.items())+ridge*t+w
        lo,hi=-2.,2.
        if grad(lo)>=0:theta=lo
        elif grad(hi)<=0:theta=hi
        else:
            for _ in range(57):
                mid=(lo+hi)/2
                if grad(mid)<0:lo=mid
                else:hi=mid
            theta=(lo+hi)/2
        fits.append({'n':n+1,'release_period':n,'cache':cache,'w':w,'theta':theta,'certificate_for_recorded_fit_inputs':fit_certificate(stats,theta,ridge,w)})
        n+=1
    if start<T:segment(T)
    totals=np.bincount(tick,minlength=17);exc=np.bincount(tick[:T0],minlength=17)
    table=[logistic_units(F(i,16)*F(c['theta_true'])) for i in range(17)]
    def weighted(count,col):return sum(int(count[i])*table[i][col] for i in range(8,17))
    actual=math.fsum(x*int(y) for x,y in zip(explore,sale[:T0]))+int(sale[T0:].sum())
    return {'instance_id':c['instance_id'],'input_sha256':identity,'status':'policy_evaluated','calibration':cal,'private_covariance_model':native,
        'actions':{'exploration':explore,'adaptive_price':1,'adaptive_customers':T-T0,'adaptive_price_interval_left':pack_array(left,'<f8')},
        'releases_R1_to_R_T_minus_1':pack_array(releases,'<f8'),'customer_sales':pack_array(np.packbits(sale,bitorder='little'),'u1'),'mle_calls':fits,'realized_revenue':actual,
        'ideal_expected_online_revenue':box(2*weighted(totals,0)-weighted(exc,0),2*weighted(totals,1)-weighted(exc,1),2*SCALE),
        'known_parameter_benchmark':box(weighted(totals,0),weighted(totals,1),SCALE),'expected_regret':box(weighted(exc,0),weighted(exc,1),2*SCALE),
        'public_price_projection_privacy_on_scalar_family':{'epsilon':0,'delta':0}}

def verify_long(c,sol,ident,calibration,Tape,verify_fit,sigmoid_bounds,ideal_privacy,checks):
    import numpy as np, math
    from fractions import Fraction as F
    long_fields(c)
    def need(ok,msg):
        if not ok:raise ValueError(msg)
    n=c['T'];t0=c['T0'];P=2**53
    need(sol['input_sha256']==ident and sol['instance_id']==c['instance_id'] and sol['status']=='policy_evaluated','instance binding')
    cal=calibration(c)
    need(cal==sol['calibration'] and sol['public_price_projection_privacy_on_scalar_family']=={'epsilon':0,'delta':0},'privacy calibration or projected guarantee')
    ideal_privacy(c,cal,checks)
    ticks=np.resize(np.array([8+int(8*x) for x in c['business_context_cycle']],dtype=np.int16),n)
    R=unpack_array(sol['releases_R1_to_R_T_minus_1'],'<f8',n-1)
    noise_stream=Tape(c['random_seed'],'cov',1); eps=np.fromiter((noise_stream.gaussian(cal['sd_cov']) for _ in range(n-1)),float,count=n-1)
    idx=np.arange(1,n);lowbit=idx&-idx;parent=idx-lowbit
    prefix=np.r_[0,np.cumsum(ticks[:-1].astype(np.int64)**2)]
    expected=np.where(parent,R[parent-1],0)+(prefix[idx]-prefix[parent])/256+eps
    need(np.max(abs(expected-R))<=5e-8,'private tree covariance release')
    native=sol['private_covariance_model'];need(native['variables']==native['constraints']==n-1 and native['nonzeros']==(n-1)+int((parent>0).sum()) and native['status']=='OPTIMAL','native count')
    costs=[]
    for i in range(17):
        lo,hi=sigmoid_bounds(F(i,16)*F(c['theta_true']))
        # The independent verifier encloses the Bernoulli threshold in 10^60 units.
        from check_feasibility import Q
        a=(lo*P+Q-1)//Q;b=(hi*P+Q-1)//Q
        need(a==b,'ambiguous Bernoulli cut');costs.append((lo,hi,a))
    purchase=Tape(c['random_seed'],'purchase',1)
    draws=np.fromiter((purchase.uniform_units() for _ in range(n)),dtype=np.int64,count=n)
    sales=draws<np.array([int(q[2]) for q in costs],dtype=np.int64)[ticks]
    bits=unpack_array(sol['customer_sales'],'u1',(n+7)//8)
    need(np.array_equal(np.packbits(sales,bitorder='little'),bits),'realized purchase observation')
    a=sol['actions'];ex=Tape(c['random_seed'],'explore',1)
    actual=[ex.uniform_units()/P for _ in range(t0)]
    need(a['exploration']==actual and a['adaptive_price']==1 and a['adaptive_customers']==n-t0,'published price selection')
    left=unpack_array(a['adaptive_price_interval_left'],'<f8',n-t0)
    m=Tape(c['random_seed'],'mle',1);calls=sol['mle_calls'];cache=c['rho'];est=0.;initial=t0;used=0;last=t0-1
    def check_segment(a,b):
        tt=ticks[a:b]/16;wish=np.clip((1-c['gamma']*tt/math.sqrt(cache))*(1+np.exp(-est*tt)),0,1)
        need(not len(wish) or np.max(abs(wish-left[a-t0:b-t0]))<4e-13,'capped-score optimal price interval')
    for pos in range(t0,n):
        cand=R[pos-1]+c['rho']
        if used<c['D_infinity'] and cand>2*cache:
            check_segment(initial,pos);need(used<len(calls),'missing private likelihood solve')
            cache=float(cand);last=pos;initial=pos
            cnt=np.bincount(ticks[:pos],minlength=17);yes=np.bincount(ticks[:pos],weights=sales[:pos].astype(int),minlength=17)
            hist={i:(int(cnt[i]),int(yes[i])) for i in range(8,17) if cnt[i]}
            est,_,_=verify_fit(calls[used],pos+1,cache,m.gaussian(cal['sd_mle']),cal['ridge_mle'],hist)
            used+=1
    check_segment(initial,n)
    need(used==len(calls) and used>0,'extra calls or inactive learning')
    revenue=math.fsum(p*int(y) for p,y in zip(actual,sales[:t0]))+int(sales[t0:].sum())
    need(abs(sol['realized_revenue']-revenue)<1e-8,'single-trajectory realized revenue')
    cnt=np.bincount(ticks,minlength=17);exc=np.bincount(ticks[:t0],minlength=17)
    for field,weights,scale in [('ideal_expected_online_revenue',2*cnt-exc,2),('known_parameter_benchmark',cnt,1),('expected_regret',exc,2)]:
        claim=sol[field];den=claim['denominator'];lo=F(claim['lower_numerator'],den);hi=F(claim['upper_numerator'],den)
        lb=F(sum(int(weights[i])*costs[i][0] for i in range(8,17)),scale*Q);ub=F(sum(int(weights[i])*costs[i][1] for i in range(8,17)),scale*Q)
        need(lo<=lb<=ub<=hi and hi-lo<=F(n,10**17),'ideal performance enclosure')
    checks.append({'one_causal_business_trajectory':True,'actual_customer_periods':n,'private_covariance_states':n-1,'mle_events':used,'last_gate_after_observations':last,'nontrivial_adaptive_price_intervals':int((left<1).sum()),'full_sales_and_covariance_replayed':True})


