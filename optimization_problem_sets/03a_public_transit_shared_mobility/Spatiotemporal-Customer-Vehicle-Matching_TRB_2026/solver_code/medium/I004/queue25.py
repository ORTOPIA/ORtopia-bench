"""P0500 medium. Continuous matching controls, not a grid optimum.

Choose the common minimum interval L. On each time segment choose a
constant target probability p in (0,1] and define the radius by the
unique solution of P(x,r)=p, using the input's count interpolation.
P is continuous and increasing in r, with limits zero and one. The
zone's passenger count x obeys x'=A-p*x/L exactly, excess supply stays
constant. The search grid affects only which probabilities are tried.

For each integration subinterval enclose x by the two endpoint counts.
Include the intervening integer knots. A radius whose interpolated P
is at least p at all these points is an upper bound on the true
radius throughout. Distance at this radius is piecewise affine in x
and nondecreasing in radius for every fixed x (rankwise conditional
means of a truncated positive distribution). Its maximum therefore
occurs at an endpoint or an intervening knot. This bounds running cost
even between integration samples. No simulation score is used as a bound.
"""
from pathlib import Path
import os,sys,json,time,math,hashlib
import numpy as np

def design(m,e,y,T,L,P,D,bins,states,steps):
    A=m/4.
    s=A*L
    x=np.linspace(s,m+2.,states)
    p=np.linspace(.10,1.,bins)
    j=x.astype(int)
    f=(x-j)[:,None]
    # Use a coarse table only for searching/choosing controls.
    N=P.shape[1]-1
    z=np.arange(0,N+1,max(1,N//2048))
    Pt=P[:,z];Dt=D[:,z]
    cdf=(1.-f)*Pt[j]+f*Pt[j+1]
    distance=(1.-f)*Dt[j]+f*Dt[j+1]
    DD=np.stack([np.interp(p,a,b) for a,b in zip(cdf,distance)])
    h=T/steps
    speeds=p/L
    eq=A/speeds
    def next_state(dt):
        return x[:,None]+(eq-x[:,None])*(-np.expm1(-dt*speeds))
    xn=next_state(h);xm=next_state(.5*h)
    dx=x[1]-x[0]
    def asgrid(v):
        t=np.clip((v-s)/dx,0.,states-1.)
        k=np.minimum(t.astype('int32'),states-2)
        return k,t-k
    ix= np.arange(bins)
    k,a=asgrid(xm)
    dm=(1.-a)*DD[k,ix]+a*DD[k+1,ix]
    cost=h*xm*(speeds*dm+y*(1.-p))
    cost[xn>x[-1]]=np.inf
    k,a=asgrid(xn)
    J=2*x
    controls=[]
    for _ in range(steps):
        Q=cost+J[k]*(1.-a)+J[k+1]*a
        chosen=np.argmin(Q,axis=1)
        controls.append(chosen)
        J=Q[np.arange(states),chosen]
    cur=m;out=[]
    for chosen in reversed(controls):
        j=int(np.clip(round((cur-s)/dx),0,states-1))
        act=chosen[j]
        out.append(p[act])
        cur+=(eq[act]-cur)*(-np.expm1(-h*speeds[act]))
    return np.asarray(out)

def evaluate(m,e,y,T,L,P,D,plan,sub=64):
    A=m/4.
    h=T/len(plan)
    assert plan.min()>0 and plan.max()<=1.
    p=plan[:,None]
    eq=A*L/p
    starts=[]
    state=float(m)
    for cc,pp in zip(eq[:,0],plan):
        starts.append(state)
        state+=(cc-state)*(-math.expm1(-pp*h/L))
    t=np.linspace(0,h,sub+1)[None,:]
    initial=np.array(starts)[:,None]
    points=initial+(eq-initial)*(-np.expm1(-p*t/L))
    X=np.concatenate([points[:,:-1].ravel(),[state]])
    low=np.maximum(1.,np.minimum(X[1:],X[:-1])-2.e-10)
    high=np.maximum(X[1:],X[:-1])+2.e-10
    assert X.min()>=1.-1.e-11 and high.max()<24 and np.max(high-low)<1.
    # Any possible intervening knot, clipped into the count interval.
    knots=np.stack((low,np.clip(np.ceil(low),low,high),high))
    j=knots.astype(np.int32)
    w=knots-j
    target=np.repeat(plan,sub)
    lo=np.zeros(target.size,dtype=np.int32)
    N=P.shape[1]-1
    hi=np.full_like(lo,N)
    # Require explicit margin on numerical CDF evaluation or take full radius.
    for _ in range(N.bit_length()):
        mid=(hi+lo)//2
        prob=(1-w)*P[j,mid]+w*P[j+1,mid]
        ok=prob.min(0)>=target+2.e-10
        hi=np.where(ok,mid,hi)
        lo=np.where(ok,lo,mid)
    full=hi==N
    if not full.all():
        chk=(1-w)*P[j,hi]+w*P[j+1,hi]
        assert np.all(chk[:,~full]>=target[~full]+1.e-10)
    distance=np.max((1-w)*D[j,hi]+w*D[j+1,hi],axis=0)+2.e-10
    dt=h/sub
    # Exact integral of the count on each subinterval.
    xbar=A*L/target+(X[:-1]-A*L/target)*(-np.expm1(-target*dt/L))/(target*dt/L)
    flow=np.sum((xbar+2.e-10)*(distance*target/L+y*(1.-target)))*dt
    return float(e+2*state+A*y*L*T/2+flow+2.e-7)

def execute(d,base,deadline,out,sha):
    assert d['dimension']==1 and d['density_grid']=='counts 1 through 24; linear interpolation'
    assert d['arrival_count_rate']=='initial_demand_count/4 for both types'
    zones=d['zones'];T=float(d['horizon'])
    assert min(z['initial_demand_count'] for z in zones)==3
    L=4./3.
    results=[None]*len(zones)
    def save():
        if any(z is None for z in results):return
        score=math.fsum(z['upper'] for z in results)+1.e-6
        result=dict(upper_bound=score,method='continuous radius from piecewise probability targets, exponential state integration and CDF/distance enclosure',case_key='P0500-medium',sense='min',instance_sha256=sha,tau=L,policy_file='zone-controls.json')
        p=out.parent/'zone-controls.json'
        p.write_text(json.dumps(results,allow_nan=False))
        result['policy_sha256']=hashlib.sha256(p.read_bytes()).hexdigest()
        tmp=out.with_suffix('.part')
        tmp.write_text(json.dumps(result,allow_nan=False));tmp.replace(out)
        print('bounded continuous objective',score,flush=True)
    for bins,states,steps,sub,size in [(161,421,48,24,8192),(321,901,96,60,32768),(401,1301,144,96,65536)]:
        for e in sorted(set(z['excess_supply_count']for z in zones)):
            if time.monotonic()>deadline-12:return
            P,D=base.table(e,size)
            for i,z in enumerate(zones):
                if z['excess_supply_count']!=e:continue
                if time.monotonic()>deadline-5:
                    save()
                    return
                m=z['initial_demand_count'];y=8./z['volume_eighths']
                trial=design(m,e,y,T,L,P,D,bins,states,steps)
                upper=evaluate(m,e,y,T,L,P,D,trial,sub)
                if results[i] is None or upper<results[i]['upper']:
                    results[i]=dict(zone=i,target=trial.tolist(),upper=upper,subdivisions=sub,table_intervals=size)
            print('finished',steps,e,math.fsum(r['upper']for r in results if r),flush=True)
        save()

if __name__=='__main__':
    n,ip,op,sec=sys.argv[1:]
    assert n=='P0500-medium'
    root=Path(os.environ['OR_ROOT'])
    sys.path.insert(0,str(root/'late'))
    import refine500
    raw=Path(ip).read_bytes()
    sha=hashlib.sha256(raw).hexdigest()
    assert sha=='bcc5f7b00a145b45abf68dfaf969a5dcf54ee5b46908c7ecd87ee31685f1c025'
    stop=min(time.monotonic()+float(sec),float(os.getenv('OR_UNTIL','inf')))-5
    execute(json.loads(raw),refine500,stop,Path(op),sha)
