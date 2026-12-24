"""Independent analytic policy replay and all-admissible-controls certificate via interval arithmetic."""
import json,math
from fractions import Fraction as F
from pathlib import Path
from flint import arb,ctx
ctx.prec=256;D=Path(__file__).resolve().parent
T=json.loads((D/'instance.json').read_bytes());P=json.loads((D/'solution.json').read_bytes())
def ab(v):
    z=F(v);return arb(z.numerator)/z.denominator
def fmt(x):return str(x)
mu=ab(T['mu']);g0,g1=(ab(u)/mu for u in T['gamma']);diff=g0-g1
scale=sum(ab(z) for row in T['covariance'] for z in row)/(2*mu)
cuts=[ab(F(i,10**6)) for i in P['cuts_microscale']];p=[ab(F(i,10**9)) for i in P['first_class_share_ppb']]
assert cuts[0]==0 and cuts[-1]>=10 and all(x<y for x,y in zip(cuts,cuts[1:])) and len(p)==len(cuts)
assert all(type(k) is int and 0<=k<=10**9 for k in P['first_class_share_ppb']) and P['negative_half_share_ppb']==500000000
a=[g1+diff*u for u in p];cost=[u**2+(1-u)**2 for u in p]
root=(arb.pi()/2).sqrt()
def mill(x,a):
    return root/a.sqrt()*(a*x*x/2).exp()*(x*(a/2).sqrt()).erfc()
def decay(l,r,a):return (-a*(r-l)*(r+l)/2).exp()
normal=root;moment=arb(0);density=arb(1)
for i,l in enumerate(cuts):
    rate=a[i];r=cuts[i+1] if i+1<len(cuts) else None
    # Antiderivatives for integral of exp(-rate*x^2/2) and x^2 times that density.
    el=(l*(rate/2).sqrt()).erfc()
    if r is None:
        m0=density*mill(l,rate);m2=(l*density+m0)/rate
    else:
        m0=density*(rate*l*l/2).exp()*root/rate.sqrt()*(el-(r*(rate/2).sqrt()).erfc())
        dn=density*decay(l,r,rate);m2=(l*density-r*dn+m0)/rate;density=dn
    assert m0>0 and m2>0
    normal+=m0;moment+=cost[i]*m2
j=moment/normal
# w=V' solves w'-a*x*w+h*x^2=j on x>0 and w'-x*w=j on x<0.
# The exponentially growing homogeneous solution is excluded at each exterior end.
def part(i,z):return cost[i]*z/a[i]+(cost[i]/a[i]-j)*mill(z,a[i])
L=cuts[-1];w=part(-1,L);mid_error=arb(0)
# Bound |(4p-2)x - (g0-g1)w(x)| on each subinterval. For p=0/1 only the inward improvement matters.
for i in reversed(range(len(p)-1)):
    l,r=cuts[i],cuts[i+1];coef=w-part(i,r);rate=a[i];ak=cost[i]/rate
    # Mills ratio decreases; use endpoint boxes for all inputs to avoid interval erfc dependency.
    for jj in range(8):
        lo=l+(r-l)*jj/8;hi=l+(r-l)*(jj+1)/8;xx=lo.union(hi)
        R=mill(hi,rate).union(mill(lo,rate));ex=decay(lo,r,rate).union(decay(hi,r,rate))
        grad=((4*p[i]-2)-diff*ak)*xx - diff*((ak-j)*R+ex*coef)
        if P['first_class_share_ppb'][i]==10**9:gg=grad.max(arb(0)).abs_upper()
        elif P['first_class_share_ppb'][i]==0:gg=(-grad).max(arb(0)).abs_upper()
        else:gg=grad.abs_upper()
        mid_error=mid_error.max(gg**2/8)
    w=part(i,l)+coef*decay(l,r,rate)
assert abs(w-j*root)<ab('1e-45')
# On the infinite tail use R_a(x)<=1/(a*x), (s+t)^2<=2s^2+2t^2.
c1=((4*p[-1]-2)-diff*cost[-1]/a[-1]).abs_upper()
c2=(diff*(cost[-1]/a[-1]-j)).abs_upper()/a[-1]
amin=g0.min(g1).min(arb(1));assert amin>0
# For arbitrary adapted controls, Ito on X^2 and X^4 gives uniform moments
# E X^2 <= 1/amin and E X^4 <= 3/amin^2 when X(0)=0.
tail_error=c1**2/(4*amin)+c2**2/(4*L**2)*3/(amin**2*L**4)
upper=j*scale;lower=(j-mid_error-tail_error)*scale
# A second bound follows from the maximal mean reversion diffusion driven by the same Brownian motion.
# Since h>=1/2, comparison with that scalar process bounds any feasible positive-part cost from below.
fast=g0.max(g1)
basic=scale/(2*fast*(1+fast.sqrt()))
lower=lower.max(basic)
den=10**9
Lnum=math.floor(float(lower.lower())*den)-1;Unum=math.ceil(float(upper.upper())*den)+1
assert ab(F(Lnum,den))<lower and ab(F(Unum,den))>upper and 0<Lnum<Unum
stats=json.loads((D/'solver-stats.json').read_bytes())
assert abs(upper-ab(stats['achieved_average']))<ab('1e-9')
out=dict(verified=True,global_bound_valid=True,policy_feasible=True,global_optimum_proven=False,global_lower=Lnum/den,certified_upper=Unum/den,
 achieved_average_interval=fmt(upper),relative_gap_bound=(Unum-Lnum)/Unum,comparison_lower=fmt(basic),
 interior_residual_bound=fmt(mid_error),tail_residual_bound=fmt(tail_error),scalar_variance_scaling=fmt(scale),poisson_matching_residual=fmt(w-j*root),
 positive_action_intervals=len(cuts),distinct_chosen_shares=len(set(P['first_class_share_ppb'])),state_dimension=2,independent_workload_dimension=1,
 native_scale='Nonanticipative control process with two nonnegative components summing to one at every time. Continuum time/state; no finite LP row or variable count.')
(D/'verification.json').write_text(json.dumps(out,indent=2)+'\n');print(out['global_lower'],out['certified_upper'],out['relative_gap_bound'],out['interior_residual_bound'])
