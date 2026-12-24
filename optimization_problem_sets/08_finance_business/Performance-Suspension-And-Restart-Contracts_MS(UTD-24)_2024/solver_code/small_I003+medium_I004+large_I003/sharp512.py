"""Piecewise cubic barriers for the original suspended Poisson contract.
The polynomial grid is used solely for a verification certificate.
Neither time, promise values, payments nor restart epochs are discretized."""
import numpy as np
from scipy.optimize import linprog
import math,time
from solve import store

proof="""Set sigma=sqrt(mu)*beta, x=W/sigma, h=beta/sigma. Total surplus
is principal payoff plus agent promise. Write it as G-L(x), where
G=(mu R-c)/r is the perpetual net active value. Let delta=rho-r.
A global upper verifies L convex nonincreasing,
 rL-rho*x*L'-J <= delta*sigma*x,
 rL-rho*x*L' <= r*(G-v)+delta*sigma*x,
 J=mu*(L(x+h)-L(x)-h L'(x)).
The first inequality is for work, the second for suspension. Monotonicity
of surplus allows payments, concavity allows martingale jumps and public
randomization. The IC jump >=h only enlarges the convex remainder.
Switching charges are omitted from this upper comparison. Deduct the
first setup cost separately: prior to first hire the discounted baseline
and any extra transfers give at most v*(1-E exp(-r tau)), by compensation
of suspended arrivals. Never hiring attains v.

The lower works with flow b and minimal jump h, paying event excess over
sigma*H and otherwise keeping all the promise. The drift is negative.
Upon reaching a*sigma, suspend without pay until A*sigma is reached,
then pay setup and resume. When a=0 suspend forever. The reverse first
inequality and the displayed continuation condition certify a lower
value for this feasible policy. In suspension W grows at rate rho W
and the discount factor up to restart is q=(a/A)^(r/rho).
 L(a)-qL(A) >= (1-q)(G-v)+q*(sigma*A+K)-sigma*a.
If a>0, every suspension lasts a strictly positive deterministic time.
The feasible policy includes the initial setup cost.

The certificate fixes continuous piecewise linear L'' by its knot
values and imposes L'(H)=0. Extend L constantly beyond H. Thus J equals
the integral of (1-u)L''(x+h u) for 0<=u<=1, integrated exactly by
two-point Gaussian quadrature on each linear piece. All inequalities
are cubic on each refined cell split at a knot minus h. Test all four
Bernstein coefficients, which bound the full cubic by convexity of
its Bernstein basis. Roundoff and residuals are covered by a vertical
shift, including a factor 1/(1-q) at the suspended boundary. The noisy
LP objective is never itself used as a bound."""

def go(d,tier,src,end):
    r,rho,mu,ml,b,c,R,K,bar=(d[k]for k in ('r','rho','mu','mu_low','b','c','R','K','W_max'))
    beta=b/(mu-ml);delta=rho-r;v=ml*R/r;G=(mu*R-c)/r
    sigma=math.sqrt(mu)*beta;h=beta/sigma
    assert G>v and delta>0 and beta>0 and K>0
    qk=np.linspace(0,1,4)
    Z=np.array([[math.comb(3,k)*t**k*(1-t)**(3-k)for k in range(4)]for t in qk])
    inverse=np.linalg.inv(Z)
    def fit(top,N,upper,a=0.,A=1.,x0=1.8):
        line=np.linspace(a,top,N+1);step=(top-a)/N
        assert 0<=a<A<top and 0<top*sigma<min(bar,mu*beta/rho)
        if step<h*1.00001:return None
        q=(a/A)**(r/rho)
        # columns are L(H), N+1 curvature knot values, and the
        # epigraph variable used only to design the upper envelope.
        basis=np.eye(N+3)
        curv=basis[1:-1]
        Lv=np.zeros_like(curv)
        Dr=np.zeros_like(curv)
        Lv[N]=basis[0]
        for j in range(N-1,-1,-1):
            Dr[j]=Dr[j+1]-.5*step*(curv[j]+curv[j+1])
            Lv[j]=Lv[j+1]-step*Dr[j+1]+step**2*(curv[j]+2*curv[j+1])/6.
        def cell(x):
            i=np.clip(((x-a)/step).astype(int),0,N-1)
            return i,(x-line[i])[:,None]
        def at(x):
            i,t=cell(x);diff=(curv[i+1]-curv[i])/step
            slope=Dr[i]+t*curv[i]+.5*t*t*diff
            val=Lv[i]+t*(Dr[i]+t*(.5*curv[i]+t*diff/6))
            return val,slope
        starts=np.ravel(np.column_stack((line[:-1],line[1:]-h)))
        ends=np.ravel(np.column_stack((line[1:]-h,line[1:])))
        x=(starts[:,None]+(ends-starts)[:,None]*qk).ravel()
        val,slope=at(x)
        # Use the current interval from the refinement, even at a
        # shared endpoint. Integrals over zero-length intervals vanish.
        right=np.repeat(line[1:],8)
        split=np.clip((right-x)/h,0.,1.)
        jump=np.zeros_like(val)
        for left,length in ((np.zeros_like(x),split),(split,1.-split)):
            for z in (.5-.5/math.sqrt(3),.5+.5/math.sqrt(3)):
                u=left+length*z
                y=x+h*u
                i,t=cell(y)
                cols=(curv[i]+(t/step)*(curv[i+1]-curv[i]))
                jump+=(.5*length*(1.-u)*(y<top))[:,None]*cols
        def bern(Q):
            Q=np.asarray(Q)
            if Q.ndim==1:return (Q.reshape(-1,4)@inverse.T).ravel()
            return (inverse@Q.reshape(-1,4,N+3)).reshape(-1,N+3)
        V=bern(val);X=bern(x)
        rest=bern(r*val-rho*x[:,None]*slope)
        work=rest-bern(jump)
        if upper:
            M=np.vstack((work,rest,basis[-1]-V,r*basis[0]))
            rhs=np.r_[delta*sigma*X,delta*sigma*X+r*(G-v),sigma*X,delta*sigma*top]
            obj=-basis[-1]
            bounds=[(None,None)]+[(0.,None)]*(N+1)+[(0.,G-v)]
        else:
            gate=Lv[0]-q*at(np.array([A]))[0][0]
            terminal=(1.-q)*(G-v)+q*(sigma*A+K)-sigma*a
            M=np.vstack((-work,-gate))
            rhs=np.r_[-delta*sigma*X,-terminal]
            obj=at(np.array([x0]))[0][0]
            bounds=[(0.,G-v)]+[(0.,None)]*(N+1)+[(0.,0.)]
        if time.monotonic()>end-8:return None
        res=linprog(obj,M,rhs,bounds=bounds,method='highs',
             options=dict(time_limit=min(90.,max(1.,end-time.monotonic()-6)),
               primal_feasibility_tolerance=1.e-9,dual_feasibility_tolerance=1.e-9))
        if not res.success:return None
        y=res.x.copy();y[1:-1]=np.maximum(0.,y[1:-1])
        if np.max(abs(y))>1.e6:return None
        # Re-evaluate every certificate, separately from solver status.
        err=max(0.,float((M@y-rhs).max()))
        correction=(err+2.e-8)/min(r,1.-q)
        y[0]+=(-1 if upper else 1)*correction
        if upper:
            loss=float(np.min(V@y+sigma*X))
            loc=int(np.argmin(V@y+sigma*X))
            x0=float(X[loc])
            peak=float(np.max(V@y))
            cutoff=np.flatnonzero(np.abs(rest@y-(delta*sigma*X+r*(G-v)))<1.e-5)
            sw=float(X[max(cutoff)]) if len(cutoff) else .22
            assert peak<=G-v+1.e-6
            result=max(v,G-loss-K)+2.e-8
        else:
            cf=V@y+sigma*X
            # These four Bernstein coefficients also give a valid
            # upper on loss by evaluating the endpoints only.
            ix=int(np.argmin(cf[::4]))*4
            x0=float(X[ix]);sw=a
            result=G-float(cf[ix])-K-2.e-8
        return dict(upper=upper,top=top,knots=N+1,curvature=y[1:-1].tolist(),tail=float(y[0]),
            residual=err,vertical_shift=correction,value=result,initial=x0,suspend=a,restart=A,
            contact=sw)
    lo,hi=-math.inf,math.inf
    best={}
    for N in (48,100,180,240,300):
        if time.monotonic()>end-15:break
        cap0=(best['contract']['top'] if 'contract' in best else 2.4)
        caps=[2.0,2.1,2.2,2.3,2.4,2.5,2.6,2.7,2.9,3.15] if N==48 else [cap0+y*max(.005,6./N) for y in (0,-1.,1.,-.5,.5)]
        for cap in caps:
            if time.monotonic()>end-15:break
            u=fit(cap,N,True)
            if u is None:continue
            if u['value']<hi:
                hi=u['value'];best['supersolution']=u
            x0=u['initial']
            if not .45<x0<cap:x0=.75*cap
            aa=min(.40,max(.06,u['contact']))
            for a,A in [(aa,aa+.01),(.265,.275),(.26,.29),(.27,.276)]:
                if time.monotonic()>end-10:break
                l=fit(cap,N,False,a,A,x0)
                if l and l['value']>lo:lo=l['value'];best['contract']=l
            print('jump barriers',N,cap,lo,hi,aa,flush=True)
            if math.isfinite(lo):store('suspension_barriers.json',dict(proof=proof.split('\n\n'),**best))
        if hi-lo<1.e-6:break
    assert v<=lo<=hi<=G
    return dict(lower_bound=lo,upper_bound=hi,global_optimum_proved=False,
             method='cubic promise barriers with exact finite Poisson jumps and periodic suspension at the endogenous threshold')

