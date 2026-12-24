"""Independent exact verification of an infinite-horizon price policy and continuous Bellman supersolution."""
from fractions import Fraction as Q
import itertools

DEN=1048576


def value(d,prices,transient):
    u=Q(d['upper_price']);r=Q(d['initial_reference']);a=Q(d['memory']);g=Q(d['discount'])
    B,A,G,L=(Q(d[k]) for k in ('demand_intercept','base_slope','gain_slope','loss_slope'))
    if not prices or len(prices)>80 or len(transient)>160 or not all(type(t)==int and 0<=t<=DEN for t in prices+transient):
        raise ValueError('Invalid infinite feasible price schedule')
    answer=Q(0)
    for j,t in enumerate(transient):
        p=u*t/DEN;answer+=g**j*max(p*(B-(A+e)*p+e*r) for e in (G,L));r=a*r+(1-a)*p
    start=r;pp=[t*u/DEN for t in prices];n=len(pp)
    fixed=(1-a)*sum(p*a**(n-1-j) for j,p in enumerate(pp))/(1-a**n)
    persistent=fixed;deviation=start-fixed;repeat=g**n
    for j,p in enumerate(pp):
        # The discounted sum of max(gain revenue,loss revenue) over repetitions
        # is at least the maximum of the two discounted infinite affine sums.
        earnings=[p*(B-(A+e)*p+e*persistent)/(1-repeat)+p*e*deviation/(1-(g*a)**n) for e in (G,L)]
        answer+=g**(len(transient)+j)*max(earnings);deviation*=a;persistent=a*persistent+(1-a)*p
    return answer


def envelope(d,w):
    if not 1<=len(w)<=512 or list(w)!=sorted(w) or not all(type(t)==int and abs(t)<1<<50 for t in w):
        raise ValueError('Invalid potential')
    U=Q(d['upper_price']);r0=Q(d['initial_reference']);a=Q(d['memory']);g=Q(d['discount'])
    B,A,G,L=(Q(d[k]) for k in ('demand_intercept','base_slope','gain_slope','loss_slope'))
    count=len(w);ys=[U*Q(v,count*DEN) for v in itertools.accumulate(w,initial=0)]
    lines=list(set((Q(v,DEN),ys[i]-Q(i,count)*U*v/DEN) for i,v in enumerate(w)))
    error=None
    for h in range(count+1):
        r=U*h/count
        for m,c in lines:
            base=g*(c+m*a*r)-ys[h]
            for e in (L,G):
                x=B+e*r+g*(1-a)*m;s=A+e
                # Exact continuous maximum of x*p-s*p^2 completed at its vertex.
                reward=Q(0) if x<=0 else (U*(x-s*U) if x>=2*s*U else x*x/(4*s))
                bound=base+reward;error=bound if error is None else max(error,bound)
    i=min(count-1,int(count*r0/U))
    h=ys[i]+(r0-U*i/count)*w[i]/DEN
    return h+error/(1-g),error
