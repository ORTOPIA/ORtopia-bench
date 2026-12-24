"""Matched two-state smooth value barriers for the original full-effort
contract. All inequalities use the exact jump generator, no diffusion
approximation or small-jump truncation in a reported bound."""
import math
import numpy as np
from scipy.special import erfc
from scipy.optimize import brentq
from solve import store

proof="""Let G be the two perpetual effort net values. Additional transfers
cost the initial promise by promise keeping. Express the candidate total
surplus (principal plus agent) as G_j-A F_j(w/sigma). Time is scaled so
r=1. With a signed IC jump s in normalized promise units, state j rate m,
and other state k, the normalized loss-generator residual is
 R=F_j-x F'_j-m(F_k(x+s)-F_j-s F'_j).
R>=0 gives a lower value for a fixed policy, R<=0 an upper value when
all admissible policies are covered. Monotonicity and concavity of the
upper surplus allow cash payments and termination lotteries.

Write e=exp(-x^2), f=e-x sqrt(pi) erfc(x), F_j=f+d_j e+t x-B.
Then f-x f'=e and f''=2e. For |s| a minimal IC jump, 0<=x<=H,
h=2H |s|+s^2, Taylor integration bounds
 (f(x+s)-f(x)-s f'(x))/e between s^2 exp(-h) and s^2 exp(h).
Consequently R/e differs from
 1-m s^2+m(d_j-d_k)-B/e
by at most |d_j|(1+2H^2)+m[(s^2+|d_k|)(exp(h)-1)+2|d_j|H|s|].
State corrections equalize the two leading terms. The code checks the
strict inequality using the error bound separately for both states.

Upper: t=0 and replace each F_j by its nonnegative part. Both original
functions are decreasing convex through H+max|s|, and nonpositive at H.
Their truncations extended by zero are globally decreasing convex.
Where F_j is active, use the supporting tangent to the original F_k
at y=x+s. The truncated extension dominates that tangent globally.
The slope difference with F'_j(x) has the sign of s, as certified by
2|s|exp(-h) minus the two small slope corrections. Thus larger feasible
IC jumps only raise the generator's minimized jump term. Where F_j=0
the residual inequality with zero slope is automatic. At a kink either
supporting branch can be used; choose the zero slope on the flat side.
A*F_j(0)<=G_j-salvage_j covers all stopping and lottery payoffs.
Minimize w+A F_j(w/sigma) to obtain an upper bound on initial profit.

Lower: B=0. Use the two minimum IC jumps and pay any excess over H sigma
at an event. Reflect positive continuous drift at this upper cap. Terminate
on reaching w<=beta_up, paying the remaining promise and using salvage.
Continuation changes preserve IC including the stopping or reflected
payments. Both derivatives at H are nonnegative, and the extrapolated
functions are convex, so clipping a jump or removing outward continuous
drift preserves the lower inequality. A*F_j>=G_j-salvage_j throughout
the terminal region. Both policies are bounded on their state domains
and the discounted comparison follows by integration of the generator."""

def go(d,tier,src,end):
    assert tier=='large' and d['r']==1
    u,v,r,R,cu,cd,us,vs=(d[k] for k in ('mu_up','mu_down','r','R','c_up','c_down','mu_up_shirk','mu_down_shirk'))
    beta=np.array([-cu/(us-u),cd/(v-vs)],float)
    mu=np.array([u,v],float)
    # Stable closed form for the two-state net profit, avoiding cancellation.
    delta=(R-cu+cd)/(r+u+v)
    gross=np.array([(-cd+v*delta)/r+delta,(-cd+v*delta)/r])
    base=np.array([r+vs,vs])*R/(r*(r+us+vs))
    gain=gross-base
    assert min(gain)>0 and beta[0]<0<beta[1]
    variance=(beta@beta)/sum(1/mu)
    pi=math.sqrt(math.pi)
    def f(x):return math.exp(-x*x)-x*pi*erfc(x)
    def trial(upper,H,ratio):
        sigma=math.sqrt(variance)*ratio
        s=beta/sigma
        diff=s[0]**2-variance/sigma**2/u
        D=np.array([diff/2,-diff/2])
        h=2*H*abs(s)+s*s
        margin=1.-mu*s*s+mu*(D-D[::-1])
        error=abs(D)*(1.+2*H*H)+mu*((s*s+abs(D[::-1]))*np.expm1(h)+2*abs(D)*H*abs(s))
        if np.any(((-margin) if upper else margin)<error+1.e-8):return None
        Y=H+max(abs(s))
        assert 2.-max(abs(D))*(2.+4*Y*Y)>1.
        assert -pi*erfc(Y)+2*max(abs(D))*Y*math.exp(-Y*Y)<0.
        lim=-s[0]
        assert 0<lim<H and v*beta[1]>sigma*H
        if upper:
            tmp=2*abs(s)*np.exp(-h)-2*(abs(D)*H+abs(D[::-1])*Y*np.exp(h))
            assert min(tmp)>1.e-7
            t=0.
            B=f(H)+max(abs(D))*math.exp(-H*H)+1.e-14
            A=(min(gain)-1.e-9)/(1.+max(abs(D)))
        else:
            B=0.
            t=pi*erfc(H)+2*H*max(abs(D))*math.exp(-H*H)+1.e-14
            A=(max(gain)+1.e-9)/(f(lim)-max(abs(D)))
        promises=[];vals=[]
        for j in range(2):
            def F(x):return f(x)+D[j]*math.exp(-x*x)+t*x-B
            def derivative(x):return sigma+A*(-pi*erfc(x)-2*x*D[j]*math.exp(-x*x)+t)
            assert derivative(lim)<0 and derivative(H)>0
            x=brentq(derivative,lim,H,xtol=1.e-14)
            assert F(x)>0
            cash=sigma*x+A*F(x)
            promises.append(float(sigma*x));vals.append(float(gross[j]-cash))
        return dict(values=vals,promises=promises,sigma=sigma,H=H,A=A,B=B,t=t,
                    correction=D.tolist(),residual=margin.tolist(),error=error.tolist())
    info={}
    for upper in (False,True):
        best=None
        for H in np.arange(3.,7.01,.025):
            a=1.;b=.93 if upper else 1.07
            for _ in range(23):
                m=(a+b)*.5
                if trial(upper,H,m) is None:a=m
                else:b=m
            q=trial(upper,H,b)
            if q is None:continue
            if best is None or ((sum(q['values'])<sum(best['values']))==upper):best=q
        assert best is not None
        info['upper' if upper else 'lower']=best
    store('maintenance_barriers.json',dict(proof=proof.split('\n\n'),**info))
    low=np.array(info['lower']['values'])-1.e-8
    hi=np.array(info['upper']['values'])+1.e-8
    assert np.all(low<hi)
    return dict(lower_bound=dict(zip(('up','down'),map(float,low))),
        upper_bound=dict(zip(('up','down'),map(float,hi))),global_optimum_proved=False,
        method='two-state smooth promise barriers with IC-direction slopes and exact finite-jump remainder control')

