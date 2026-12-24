"""P0505 finite-index periodic routing with discounted idle quantiles.

Assign all high customers H to the first server, preempting low customers
L in FIFO order. Send L arrivals whose floor((n*j+r)/m) increases there.
Route remaining L jobs to the dedicated second server. Use a small amount
of preliminary processing on the dedicated queue, strictly less than its
minimum service duration and earliest first assigned arrival time. This
server executes whenever work is waiting. Otherwise it advances just that
amount after each previous completion, and stops. This uses only arrival
and departure history. Since no completion can occur during preliminary
service, (2.2)-(2.5) hold including nonnegative populations. Its departures
D_n'=max(A_n-c,D'_(n-1))+S_n equal the usual D_n-c by induction, giving
a multiplicative departure credit exp(g*c).

For the first server take the exponential workload certificate below.
Condition on observable arrival histories, given an independent exponential
observation. An arrival age y before the minimum gap s leaves the current
gap mark unknown, giving mean residual factor
    exp(v*(s-y))*(p+q exp(v*(long-s))).
For age beyond s the long mark is known, giving exp(v*(long-y)).
Multiply by the periodic routing factor b_L^(C_n-Cmax). Let F0 be the
product of these two conditional factors, I the idle event, and B the
upper bound for E[F0 1_I] obtained below. The following argument uses
the original independent arrival and service streams without conditioning
on idleness. For any threshold z>0,
 z P(I) <= B + E[(z-F0)_+ 1_eligible] - E[(F0-z)_+ 1_initial].
Eligibility is any necessary condition on idleness, and initial denotes
the period before either first arrival, always idle. Lower-bound the
last term by the positive part of E[(F0-z) 1_initial], integrated over
the two independent first-gap types.

Evaluate the positive deficit using a time lattice with cells shorter
than the minimum gap. At the left endpoint the latest renewal at index
b with arrival count n modulo m has mass u[b,n] times the survival
probability of the current gap. The renewal recursion for u includes
all prior arrival histories and starts with mass one at (0,0). The
residual factors decrease until the next gap threshold. In a cell
containing such a threshold retain only the routing factor at the left
endpoint. This remains valid to within 1e-9 even if an arrival occurs:
an unassigned L arrival multiplies the routing factor by b_L^(j/m),
but the mean reset factor offsets it to within the checked tolerance
at reset. For the remainder of that same cell the new reset can decay,
so in every threshold-crossing cell include exp(-v*cell_width) as an
extra lower factor. At an assigned arrival routing only increases.
The true product is always at least one. Round log factors down and
drop bins above a cap to the cap itself.

To be idle during a cell, any latest job already assigned here at the
left endpoint must fit its service time by the right endpoint. Test this
separately for the two latest arrivals when so assigned. Conditional on
arrival histories, their independent service marks may be presampled
because the routing is fixed. Independent class histograms convolve
exactly on the log lattice. Missing recurrence mass and the time tail,
with a numerical allowance, receive factor one. Zero padding prevents
FFT wraparound. No assumption of independence of the idle event and the
clocks is used.

For shared low costs the original active-head correction improves further:
the complete long tail has integral -delta*(mu*delta/2-1) for
delta=long-short. Every prefix integral is nonpositive and discount in
effort time is nonincreasing. A completed long service therefore earns at
least this saving times the discount at completion. Discounted starts Z
satisfy Z<=D+1 where D is discounted completions, by at most one unfinished
head at observation. Expected short completions are at most p Z, hence
long completions at least q D-p. Use the previous upper queue bound to
lower-bound D. All numerical operations use conservative outward margins
and integer probability propagation as explained below.
Observation is at an independent Exp(g) time. For shared and dedicated
servers separately consider remaining work W in physical service units.
Let R_i be residual time to the next arrival of type i (even if that
arrival is not routed here), b_i=E exp(-theta*S_i), and t_i the fraction
routed here. Choose positive v_i with E exp(v_i A_i) <= b_i^-t_i and
theta <= g+sum v_i. For low arrivals let C_n=nt-floor((nj+r)/m) and
Cmax=(m-1-r)/m with t=j/m. Then
  F=exp(-g*time-theta*W+sum_i v_i*R_i) * b_L^(C_n-Cmax).
At an L arrival the expected multiplier is E exp(v A) b^t <= 1;
at H arrivals use t=1. Simultaneous arrivals have independent updates.
Between arrivals log F has derivative <= -theta*1{idle}. At idle W=0
and the factors after exp(-g*time) are >=1. Integration and expectation
therefore give E integral exp(-g*time) idle <=
  b_L^(-Cmax-t) * (1/b_H if shared else 1) / theta.
This is checked with slack in the drift and all jump inequalities.

High departures at Exp(g) equal their discounted count. Compute a
lower bound via Lindley recursion, interpolating each wait on a lattice and
rounding all masses and discounts down using integer arithmetic.
For a fixed future sample all later discounted departure factors are
exp(-g*max(c+W,d)) as functions of starting workload W. Their second
derivative in distribution is bounded above by g^2: any kink in these
functions is downward. Thus linear interpolation over a grid cell of
width h may overestimate by at most g^2*h^2/8. Telescoping over every
preceding interpolation for arrival n, total error is at most this
times sum (n-1)u^n = (u/(1-u))^2, where u=E exp(-g*A). Unassigned
jobs contribute zero. All omitted terms are nonnegative. The dedicated
low stream uses the same recursion, with zero work at skipped arrivals. For any dedicated uninterrupted
stream with b=E exp(-g*S), activity probability at observation equals
D*(1-b)/b for expected departure count D.

For shared low queue W_L, E W_L=E A_L/mu - (1-P_H-P_idle)/g.
Waiting service marks are unobserved iid, hence E Q_L - mu E W_L is
only the head correction. While interrupted it is <=1 and thus costs
at most P_H. During active periods its discounted integral per started
job is <= mu*s_short^2/2 times the start discount: up to the first
landmark s the mean correction is mu*age; the long-only part has
correction 1-mu*(long-age), whose every prefix integral is <=0 since
mu*(long-short)>=2. Discount in effort time is nonincreasing including
across interruptions. The expected discounted starts are <= arrivals.
Finally H holding cost minus the coefficient of H departures is
positive, permitting a lower bound on D_H throughout.
"""
import os
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMBA_NUM_THREADS'):os.environ[key]='1'
from pathlib import Path
import math,os,sys,json,hashlib
import numpy as np
from scipy.optimize import brentq
from numba import njit

def law(row,rate):
    x,y=row['atoms'];p,q=row['probabilities']
    assert 0<x<y and 0<p<1 and p+q==1 and p*x+q*y==1
    return x/rate,y/rate,p,q

def mg(a,x):
    s,l,p,q=a
    return p*math.exp(x*s)+q*math.exp(x*l)

def slopes(A,S,g,t):
    def slope(a,s,r,th):
        b=mg(s,-th)
        return brentq(lambda z:mg(a,z)-b**(-r),0.,-math.log(b)/a[0]*1.05+1.e-6)
    def vs(th):
        return [slope(a,s,r,th)for a,s,r in zip(A,S,t)]
    theta=brentq(lambda z:z-g-sum(vs(z)),g,1000.)
    theta*=1-1.e-6
    v=[x*(1-1.e-10) for x in vs(theta)]
    return theta,v

def idle(A,S,g,t,cm,param,verify):
    th,v=param
    if verify:
        assert th>0 and min(v)>0 and g+sum(v)-th>1.e-10
        for a,s,f,w in zip(A,S,t,v):
            assert mg(a,w)*mg(s,-th)**f<1-1.e-14
    return math.prod(mg(s,-th)**(-r)for r,s in zip(t,S))*mg(S[-1],-th)**(-cm)/th

@njit
def flprod(x,f):
    # exact floor(x*f / 2**32), intermediate products fit signed 64 bits
    return ((x>>16)*f+(((x&65535)*f)>>16))>>16

@njit
def walk(n,bins,start,trans,offset,disc,route):
    now=np.zeros(bins,dtype=np.int64)
    now[0]=start
    val=0
    for step in range(n):
        assigned=route[step%len(route)]
        nxt=np.zeros_like(now)
        for k in range(bins):
            x=now[k]
            if x==0:continue
            if assigned:
                val+=flprod(x,disc[k])
            for l in range(4+4*assigned):
                dest=max(0,k+offset[assigned,l])
                if dest<bins:nxt[dest]+=flprod(x,trans[assigned,l])
        now=nxt
    return val

def lindley(aa,ss,g,route,scale=14000):
    from fractions import Fraction as F
    bins=int(scale*1.65);mass=2**46;factor=2**32
    u=mg(aa,-g);b=mg(ss,-g)
    n=math.ceil(math.log(1e-10)/math.log(u))
    assert n<10000 and u<.999
    trans=np.zeros((2,8),dtype='i8')
    shift=np.zeros((2,8),dtype='i8')
    for a in (0,1):
        for i in range(a+1):
            for j in range(2):
                z=(ss[i]*a-aa[j])*scale
                for l in (0,1):
                    w=math.floor(z)+l
                    coef=(ss[i+2] if a else 1.)*aa[2+j]*math.exp(-g*aa[j])
                    ix=4*i+2*j+l
                    trans[a,ix]=max(0,int((coef*(1-abs(w-z))-1.e-10)*factor))
                    shift[a,ix]=w
        assert trans[a].sum()<factor
    disc=np.floor((np.exp(-g*np.arange(bins)/scale)*b-1.e-13)*factor).astype('i8')
    assert disc.min()>0 and disc.max()<factor
    raw=walk(n,bins,int(mass*(u-1.e-13)),trans,shift,disc,np.asarray(route,dtype='i8'))
    assert 0<raw<400*mass
    error=(g/scale*u/(1-u))**2/8+1.e-10
    return raw/mass-error,dict(max_jobs=n,scale=scale,bins=bins,raw=raw,den=mass,interpolation_error=error)


@njit
def renewal_u(m,n,l,h,p,q):
    # Lower masses of renewal at lattice index t with count k mod m.
    a=np.zeros((n+1,m));a[0,0]=1.
    for t in range(l,n+1):
        for k in range(m):
            x=p*a[t-l,k-1]
            if t>=h:x+=q*a[t-h,k-1]
            a[t,k]=max(0.,x-2e-15)
    return a

@njit
def binning(first,last,num,den,L,H,P,Q,u,fac,short,v,D,service,assigned,size):
    out=np.zeros((last-first,size))
    m=len(fac)
    for step in range(first,last):
        t=step*den//num
        age=(step*den)%num
        total=0.
        for b in range(max(0,t-H+1),t+1):
            el=(t-b)*num+age
            surv=1. if el<L*num else Q
            limit=L if el<L*num else H
            f=v*(limit*num-el-den)/(num*den)
            if el<L*num:f+=short
            if el+den>=limit*num:f=-v/num
            for j in range(m):
                prob=max(0.,surv*u[b,j]-1.e-16)
                if prob==0:continue
                ix=max(0,min(size-1,int((f+fac[j]-1e-9)*D)))
                total+=prob
                if b>0 and assigned[j]:
                    agehi=(el+den)/(num*den)
                    if agehi+1.e-11<service[0]:continue
                    if agehi+1.e-11<service[1]:prob*=service[2]
                out[step-first,ix]+=prob
        assert total<1.+1e-8
        out[step-first,0]+=max(0.,1.-total)+1.e-10
    return out

def occupancy(ah,al,sh,sl,g,m,j,r,pr,units=2000,gran=40):
    from fractions import Fraction
    from scipy.fft import rfft,irfft,next_fast_len
    th,vs=pr
    d=int(gran/min(ah[0],al[0]))
    H=math.ceil(d*13/g)
    assert min(ah[0],al[0])*d>1
    budget=g*idle([ah,al],[sh,sl],g,[1.,j/m],(m-1-r)/m,pr,True)
    def data(a,v,fac):
        # Published durations are small rationals.
        lo,hi,p,q=a
        x=Fraction(lo).limit_denominator(100000)
        y=Fraction(hi).limit_denominator(100000)
        assert abs(lo-float(x))+abs(hi-float(y))<1.e-15
        den=math.lcm(x.denominator,y.denominator)
        L=int(x*den);T=int(y*den)
        u=renewal_u(len(fac),H*den//d+1,L,T,p,q)
        return (d,den,L,T,p,q,u,np.array(fac),math.log(p+q*math.exp(v*(hi-lo))),v,units)
    b=mg(sl,-th)
    X=data(ah,vs[0],[0.])+(sh,np.ones(1,dtype=np.int64))
    Y=data(al,vs[1],[math.log(b)*(((k*j+r)%m-m+1)/m)for k in range(m)])+(sl,np.array([int((k*j+r)//m>((k-1)*j+r)//m)for k in range(m)]))
    # At an unassigned arrival the routing factor drops by b^(j/m).
    # Fresh expected reset offsets it, up to the checked negligible slack.
    assert mg(al,vs[1])*b**(j/m)>1.-1.e-10
    size=int(units*max(.08,vs[0]*ah[1],vs[1]*al[1]-math.log(b)))+2
    M=next_fast_len(size*2,real=True)
    total=np.zeros(M//2+1,complex)
    for start in range(0,H,1536):
        stop=min(start+1536,H)
        weights=np.exp(-g*np.arange(start,stop)/d)*(-math.expm1(-g/d))
        a=binning(start,stop,*X,size)
        b0=binning(start,stop,*Y,size)
        total+=weights@(rfft(a,M,axis=1)*rfft(b0,M,axis=1))
    prob=np.maximum(0.,irfft(total,M))+1.e-12
    prob[0]+=math.exp(-g*H/d)+1.e-9
    assert .2<=prob.sum()<=1.00001
    # Before either first arrival, the shared server MUST be idle.
    # Add positive excess over the threshold on that disjoint event.
    mass=spent=0.
    rate=g+sum(vs)
    for i in range(2):
        for k in range(2):
            z=min(ah[i],al[k]);pr0=ah[2+i]*al[2+k]
            mass+=pr0*(-math.expm1(-g*z))
            spent+=pr0*math.exp(vs[0]*ah[i]+vs[1]*al[k])*g/rate*(-math.expm1(-rate*z))
    spent*=b**(-(m-1-r)/m)
    lam=np.exp(np.arange(M)/units)
    saving=lam*np.cumsum(prob)-np.cumsum(lam*prob)
    dual=(budget+1.e-9+saving-np.maximum(0.,spent-mass*lam-1.e-10))/lam
    return float(np.min(dual)+1.e-8)/g
def solve_tier(c):
    p=c['base_instance']['parameters'];g=p['discount_rate']
    h=p['holding_costs'];hi=int(h[1]>h[0]);lo=1-hi
    mu=p['system_rates']['service'];lam=p['system_rates']['arrival']
    A=[law(x,y)for x,y in zip(p['renewal']['arrival'],lam)]
    S=[[law(x,y)for x,y in zip(row,mu0)]for row,mu0 in zip(p['renewal']['service'],mu)]
    ah,al=A[hi],A[lo];sh=S[hi][0];sl,sd=S[lo]
    uh,ul=mg(ah,-g),mg(al,-g)
    bh,bd=mg(sh,-g),mg(sd,-g)
    dep,grid=lindley(ah,sh,g,[1])
    scale=g*math.sqrt(p['n']);m0=mu[lo][0]
    assert (sl[1]-sl[0])*m0>=2.
    assert h[hi]>h[lo]*(m0/g+1)*(1-bh)/bh*(1.+g*(sl[1]-sl[0])*(m0*(sl[1]-sl[0])/2.-1.)*sl[3])
    QH=uh/(1-uh)-dep;PH=dep*(1-bh)/bh
    assert 0<PH<1
    def val(m,j,r,scale2=18000,N=4800):
        assert 1<=j<m and math.gcd(j,m)==1 and 0<=r<m
        a=j/m
        pr=slopes([ah,al],[sh,sl],g,[1.,a])
        v=occupancy(ah,al,sh,sl,g,m,j,r,pr,units=N,gran=55)
        ns=sum(ul**i for i in range(1,m+1)if (j*i+r)//m>(j*(i-1)+r)//m)/(1-ul**m)
        nd=ul/(1-ul)-ns
        QS=ns+m0*((PH-1)/g+v)+PH+g*m0*sl[0]**2/2*ns
        delta=sl[1]-sl[0]
        tail=g*delta*(m0*delta/2.-1.)
        assert tail>=0.
        # Additional conservative correction based on the original upper estimate
        # raw increases with the true high departure count; total cost
        # is decreasing in that count, even after the correction.
        QS-=tail*max(0.,sl[3]*(ns-QS)-sl[2])
        route=[int((j*i+r)//m==(j*(i-1)+r)//m)for i in range(1,m+1)]
        dd,gd=lindley(al,sd,g,route,scale2)
        credit=min((1+route.index(1))*al[0],sd[0])-1.e-9
        assert credit>0
        QD=nd-dd*math.exp(g*credit)
        grid['dedicated_low']=gd
        total=(h[hi]*QH+h[lo]*(QS+QD))/scale
        return total,dict(shared_idle_integral=v,advance=credit,price=pr,high_queue=QH,
                          shared_low=QS,dedicated_low=QD,high_departures=dep,grid=grid)
    return val

SEEDS={
    'P0505-small':('bc08c91eca763a4b2dc98dcd76c0480615620d434de546b15ea32ddf5764417a',[13,7,12]),
    'P0505-medium':('5c72de71f31dd9ec2c8322911e10f5e87d6ccb9edf45ed4db484c6460955f931',[19,10,18]),
    'P0505-large':('4151a0c388102fe97d7f9bd37063825af288be9b3a4fc2e953bd50a46c9d37cb',[13,7,12])
}
def run(E):
    n=E['n'];src=Path(E['src'])
    sha,route=SEEDS[n]
    assert sha==hashlib.sha256(src.read_bytes()).hexdigest() and json.loads(src.read_bytes())==E['d']
    x,certificate=solve_tier(E['d'])(*route)
    return dict(upper_bound=float(x)+.00001,instance_sha256=sha,case_key=n,inputs=[sha,None],
        method='Discounted joint renewal-age histogram at shared-server idle epochs and nonanticipating dedicated processing',
        policy='Strict preemptive high priority on server 0, balanced low dispatch, safe preliminary processing on dedicated server 1',
        routing=route,certificate=certificate,proof=__doc__,numerical_padding=.00001,formal_interval_arithmetic=False)

if __name__=='__main__':
    n,fi,fo,_=sys.argv[1:]
    src=Path(fi)
    res=run(dict(n=n,src=src,d=json.loads(src.read_bytes())))
    Path(fo).write_text(json.dumps(res,allow_nan=False))
    print(n,res['upper_bound'],flush=True)

