import fcntl
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import factorial,isqrt
from pathlib import Path
import signal
import sys
import time

P=Path(__file__).resolve().parent
A=P if (P/'case.json').exists() else P.parent
S=10**40
class I:
    def __init__(self,a,b=None):self.lo=a;self.hi=a if b is None else b;assert self.lo<=self.hi
    @classmethod
    def fromq(cls,x):
        q=Q(x)*S;return cls(q.numerator//q.denominator,-(-q.numerator//q.denominator))
    def __add__(self,b):
        b=iv(b);return I(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,b):return self+-iv(b)
    def __rsub__(self,b):return iv(b)+-self
    def __mul__(self,b):
        b=iv(b);v=[x*y for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
        return I(min(v)//S,-(-max(v)//S))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=iv(b);assert b.lo>0
        return self*I(S*S//b.hi,-(-S*S//b.lo))
    def __rtruediv__(self,b):return iv(b)/self
def iv(x):return x if isinstance(x,I) else I.fromq(x)
def sqrt(x):
    x=iv(x);assert x.lo>=0
    a=isqrt(x.lo*S);b=isqrt(x.hi*S)
    return I(a,b+(b*b<x.hi*S))
def exppt(x):
    if x<0:return 1/exppt(-x)
    z=I(x);assert x<=12*S
    term=iv(1);s=term
    for k in range(1,115):
        term=term*z/k;s=s+term
    tail=term*z/115*2
    return I(s.lo,(s+tail).hi)
def exp(z):
    z=iv(z);return I(exppt(z.lo).lo,exppt(z.hi).hi)
def atan_inv(n):
    x=Q(1,n)
    s=sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(52))
    return I(iv(s).lo,iv(s+x**105/105).hi)
PI=16*atan_inv(5)-4*atan_inv(239)
DENS=1/sqrt(2*PI)
def phi(z):return DENS*exp(-z*z/2)
def positive_cdf_endpoint(x):
    assert 0<=x<=5*S
    z=I(x);z2=z*z/2;t=z;total=t
    # For every w>=0 the odd/even Maclaurin polynomials enclose exp(-w).
    # Integrate them over [0,x] and propagate every arithmetic rounding.
    for k in range(1,110):
        t=-t*z2*(2*k-1)/(k*(2*k+1));total=total+t
    nxt=-t*z2*219/(110*221)
    lo=iv(Q(1,2))+DENS*total;hi=iv(Q(1,2))+DENS*(total+nxt)
    return I(lo.lo,hi.hi)
def normal(z):
    z=iv(z)
    def pt(x):return positive_cdf_endpoint(x) if x>=0 else 1-positive_cdf_endpoint(-x)
    return I(pt(z.lo).lo,pt(z.hi).hi)
def enclosed(x,places=6):
    m=10**places
    return [str(Q(x.lo*m//S,m)),str(Q(-(-x.hi*m//S),m))]
def read(p):return json.loads(p.read_bytes())
def sha(p):return sha256(p.read_bytes()).hexdigest()
def save(name,data):
    p=P/name;t=p.with_suffix('.tmp');t.write_text(json.dumps(data,indent=2)+'\n');t.replace(p)
def calculate():
    c,s,pol=read(A/'case.json'),read(A/'solution.json'),read(P/'reflection-policy.json')
    assert sha(A/'case.json')==pol['previous_case_sha256']=='a9403088aee721690249a09c4629c8cae19188c45f2855ade76c6e288a82052b'
    assert sha(A/'solution.json')==pol['previous_solution_sha256']=='2661b4185207b49e60429c4258e725686d069218ca3546414dff1261c9eb301d'
    assert c['up_cost']==c['down_cost']==c['holding']==c['lead_days']==1 and c['backlog']==3 and c['initial_profile']=='X0(u)=a min(u,1)'
    obs=[Q(q) for _,q in c['selected_days']];n=len(obs);a0=sum(obs)/n
    v0=sum((x-y)**2 for x in obs for y in obs)/(2*n*n)
    assert n==46 and -a0==Q(s['mu'])==Q(pol['drift']) and v0==Q(s['sigma_squared'])==Q(pol['variance'])
    ag=iv(a0);v=iv(v0);g=iv(Q(c['discount_per_day']));sd=sqrt(v)
    b=iv(Q(pol['floor']));d=b-ag;assert d.lo>=0
    # Independent hitting-time roots of (v/2)lambda^2 +/- a*lambda = gamma.
    R=sqrt(ag*ag+2*g*v)
    maxrate=(ag+R)/v
    minrate=2*g/(ag+R)
    r=1/maxrate;discount=exp(-g)
    # Transient integral: divide each Taylor coefficient by k+3/2.
    qg=Q(c['discount_per_day'])
    series=sum((-qg)**k/(factorial(k)*(Q(3,2)+k)) for k in range(8))
    transient=4*sd*DENS*I(iv(series).lo,iv(series+qg**8/(factorial(8)*(Q(3,2)+8))).hi)
    # Condition on Z. Integral over the exponential draw yields
    # (z-r+r*exp(-z/r))*1{z>0}, z=-d-sd*Z.
    t=d/sd
    beta=sd/r
    f_neg=sd*phi(t)-(d+r)*normal(-t)+r*exp(t*beta+beta*beta/2)*normal(-t-beta)
    assert f_neg.lo>0
    adjustment=d+1/minrate
    stationary=discount/g*(d+r+4*f_neg)
    upper=adjustment+transient+stationary
    # Full-policy lower bound. Gamma-tilted holding slopes sum to 4.
    # The extra coefficient left on discounted removals is 2 - (1-exp(-g))/g > 0.
    assert (2-(1-discount)/g).lo>0
    kappa=g*exp(g);p=(3-kappa)/4
    lo,hi=Q(0),Q(1)
    for _ in range(42):
        mid=(lo+hi)/2;f=normal(iv(mid))
        if f.hi<p.lo:lo=mid
        elif f.lo>p.hi:hi=mid
        else:break
    assert normal(iv(lo)).hi<=p.lo and normal(iv(hi)).lo>=p.hi
    z=I(iv(lo).lo,iv(hi).hi)
    m=4*sd*phi(z)
    lower=ag/g+transient+discount/g*m
    assert upper.hi<iv(s['policy_cost_upper']).lo and lower.lo>iv(Q(s['global_lower_bound_exact'])).hi
    assert lower.hi<upper.lo
    ul,uu=enclosed(upper)
    ll,lu=enclosed(lower)
    assert Q(ul)<=Q(str(pol['diagnostic_cost']))<=Q(uu) and Q(ll)<=Q(str(pol['diagnostic_global_lower']))<=Q(lu)
    return dict(problem='III-07',all_adapted_policies_lower_bound=ll,feasible_policy_upper_bound=uu,
       all_policy_lower_expression_enclosure=[ll,lu],feasible_policy_cost_enclosure=[ul,uu],
       costs_are_total_discounted=True,global_optimality_proven=False,original_global_lower=s['global_lower_bound_exact'],
       original_feasible_upper=s['policy_cost_upper'],floor=pol['floor'],control_cost_interval=enclosed(adjustment),
       day_zero_to_one_holding_interval=enclosed(transient),stationary_discounted_holding_interval=enclosed(stationary),
       newsvendor_quantile_interval=enclosed(z,10),expected_one_day_tilted_cost_interval=enclosed(m,9),
       exact_arithmetic='Integer endpoints over 10**40; square roots by isqrt, exponential, CDF and Machin pi by analytic Taylor remainders.',
       source_archive='62bbed065229254b58bdcbcf543238435ec56d9d',passed=True)
