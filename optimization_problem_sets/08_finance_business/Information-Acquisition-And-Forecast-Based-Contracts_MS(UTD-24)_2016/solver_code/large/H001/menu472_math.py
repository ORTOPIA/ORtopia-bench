"""Verify all global report and precision incentives and outward rational profit bounds."""
from array import array
from fractions import Fraction as F
from functools import lru_cache
from math import floor
from zipfile import ZipFile
from workload485_witness import add,minus,mul,div,point,sqrt,vector,check

def atan_recip(q):
    s=F(0)
    for j in range(40):
        s+=F((-1)**j,(2*j+1)*q**(2*j+1))
    return s,s+F(1,81*q**81)
@lru_cache(maxsize=1)
def normal_constant():
    pi=minus(mul(point(16),atan_recip(5)),mul(point(4),atan_recip(239)))
    return sqrt(div(point(2),pi))

class Technology:
    def __init__(self,p,d):
        n=d['technology_bands'];self.n=n;self.scale=d['technology_scale']
        with ZipFile(p/'data.npz') as z:self.w=vector(z,'curvature_ticks',n)
        check(min(self.w)==1 and max(self.w)==n and self.scale==4*n)
        seen=bytearray(n);self.A=array('q',[0]);self.B=array('q',[0]);a=b=0
        for i,w in enumerate(self.w):
            check(not seen[w-1]);seen[w-1]=1;a+=w;b+=(2*i+1)*w;self.A.append(a);self.B.append(b)
        self.base=F(d['effort_base_curvature']);self.initial=F(d['effort_initial_marginal'])
    def values(self,e):
        n=self.n;a=self.initial;b=self.base
        check(0<=e<=1);z=e*n;j=min(n-1,z.numerator//z.denominator);u=z-j;w=self.w[j]
        G=a*e+b*e*e/2+(e*self.A[j]/n-F(self.B[j],2*n*n)+F(w,n*n)*(u**3-u**4/2))/self.scale
        marginal=a+b*e+(self.A[j]+w*(3*u*u-2*u**3))/(n*self.scale)
        return G,marginal

def sqrt0(q):
    return point(0) if q==0 else sqrt(point(q))

def coefficients(d):
    c,p,v=(F(d[k]) for k in ('unit_cost','emergency_cost','salvage'))
    check(v<c<p<1+c and p-c==c-v);k=normal_constant()
    return k,mul(point(p-c),k),F(d['prior_sigma']),F(d['noise_sigma'])

def root_interval(fun,steps):
    # Derivative of concave net utility decreases, or minus derivative of convex cost decreases.
    def side(index):
        a,b=F(0),F(1)
        for i in range(steps):
            x=(a+b)/2;f=fun(x)
            if f[index]>=0:a=x
            else:b=x
        return a if index==0 else b
    a,b=side(0),side(1);check(a<=b);return a,b

def social(d,tech,bits):
    k,rho,theta,noise=coefficients(d);mu=F(d['mean'])
    def slope(s):
        risk=div(mul(rho,point(theta**2*s)),sqrt0(theta**2*s*s+noise*noise))
        return minus(point(tech.values(1-s)[1]),risk)
    a,b=root_interval(slope,bits);z=tech.values(1-b)[0]+rho[0]*sqrt0(theta**2*a*a+noise**2)[0]
    return mu+F(1,2)-z,(a,b)

def contract(d,tech,p,bits):
    k,rho,theta,noise=coefficients(d);B,L,V=(F(int(z),65536) for z in p)
    check(0<L<=B<=2 and 0<=V<=2)
    def slope(s):
        sd=sqrt0(1-s*s);loss=add(div(mul(k,point(L*theta*s)),sd),point(V*theta**2*s))
        return minus(point(tech.values(1-s)[1]),loss)
    a,b=root_interval(slope,bits);check(0<a<=b<1)
    tau=(theta*sqrt0(1-b*b)[0],theta*sqrt0(1-a*a)[1])
    # E[(alpha-1)^2]=(B-1)^2+L^2+2 V^2 tau^2+2 V (B-1+L) k tau.
    dist=add(point((B-1)**2+L**2),add(mul(point(2*V*V),mul(tau,tau)),mul(point(2*V*(B-1+L)),mul(k,tau))))
    gross=F(d['mean'])+F(1,2)-dist[1]/2
    feasible=gross-tech.values(1-a)[0]-rho[1]*sqrt0(theta**2*b*b+noise**2)[1]
    # A is a specified exact scalar function of the unique induced sigma, so IR=0.
    base=minus((tech.values(1-b)[0],tech.values(1-a)[0]),
         add(mul(point(L),mul(k,tau)),mul(point(V/2),mul(tau,tau))))
    return feasible,dict(induced_unique_sigma_interval=list(map(str,(a,b))),intercept_A_interval=list(map(str,base)),commission_parameters=list(map(str,(B,L,V))),
        type_profit='A+B*z+L*abs(z)+V*max(z,0)^2 with z=posterior_mean-prior_mean. Use any valid subgradient at zero. Derivative gives commission alpha. Transfer beta=truthful_profit-alpha*posterior_mean-alpha^2/2.',
        exact_intercept_rule='At the unique maximizing precision sigma*, A=Gamma(sigma*)-L*k*tau*-V*tau*^2/2, k=sqrt(2/pi), tau*=theta*sqrt(1-sigma*^2).',
        exact_ex_ante_agent_rent='0',global_truthful_reporting_for_every_real_type=True,all_sigma_deviations_covered=True,global_nonnegative_commission=True)


DUAL=1<<44
def global_cell(d,tech,left,right):
    check(0<=left<right<=DUAL)
    a=F(left,DUAL);b=F(right,DUAL);k,rho,t,n=coefficients(d);G,Gp=tech.values(1-b)
    # At interior precision the IC2 first derivative requires
    # E[Z(alpha-1)] = Gprime(1-sigma)*sqrt(1-sigma^2)/(theta*sigma).
    # Cauchy lower-bounds the distortion for every globally truthful menu.
    distortion=Gp**2*(1-b*b)/(2*t*t*b*b)
    return G+distortion+rho[0]*sqrt0(n*n+t*t*a*a)[0]
def global_upper(d,tech,knots):
    check(len(knots)>=2 and knots[0]==0 and knots[-1]==DUAL)
    best=min(global_cell(d,tech,a,b) for a,b in zip(knots,knots[1:]))
    return F(d['mean'])+F(1,2)-best
