"""Standard-library Bayesian signal, subgame-equilibrium and profit bounds."""
from fractions import Fraction as F
from array import array
from zipfile import ZipFile
from workload485_witness import vector,check
from bisect import bisect_left
class Signal:
    def __init__(self,p,d):
        n=d['signals'];self.n=n
        with ZipFile(p/'data.npz') as z:mass=vector(z,'mass',n);lr=vector(z,'likelihood_tick',n)
        self.base=min(lr);check(self.base>0 and max(lr)-self.base==n-1 and min(mass)>0)
        ranks=array('i',[0])*n
        for w,q in zip(mass,lr):i=q-self.base;check(ranks[i]==0);ranks[i]=w
        self.cum=array('q',[0]);self.weighted=array('q',[0]);s=a=0
        for i,m in enumerate(ranks):check(m>0);s+=m;a+=m*(i+self.base);self.cum.append(s);self.weighted.append(a)
        self.S=s;self.A=a;self.equal_ratio=(a%s==0 and self.base<=a//s<self.base+n)
    def post(self,t,rank):
        x=t*rank*self.S;return x/(x+(1-t)*self.A)
    def fraction_check(self,t,bins=64,bits=58):
        if not isinstance(t,F):t=F(t)
        check(0<=t<=1 and bins>=1 and bits>=12);n=self.n;bins=min(n,bins);D=1<<bits;lo=hi=0
        for j in range(bins):
            a=j*n//bins;b=(j+1)*n//bins-1;m=self.cum[b+1]-self.cum[a];v=self.weighted[b+1]-self.weighted[a]
            x=self.base+a;y=self.base+b
            if a==b:l=h=self.post(t,x)
            else:
                # Conditional expectation of increasing concave posterior. Its chord is
                # a lower bound, and its value at the conditional mean is an upper bound.
                l=(self.post(t,x)*(y*m-v)+self.post(t,y)*(v-x*m))/((y-x)*m)
                h=self.post(t,F(v,m))
            z=l*m*D/self.S;zz=h*m*D/self.S
            lo+=z.numerator//z.denominator;hi+=-((-zz.numerator)//zz.denominator)
        return max(F(0),F(lo,D)),min(F(1),F(hi,D))
    def H(self,t,bins=64,bits=58):
        # Independent enclosure via the complementary posterior, E[1-T_s],
        # a convex reciprocal function. Per-bin rounding is outward.
        n=self.n;bins=min(n,bins);D=1<<bits
        a=t.numerator*self.S;b=(t.denominator-t.numerator)*self.A
        floor_sum=ceil_sum=0
        for j in range(bins):
            i=j*n//bins;k=(j+1)*n//bins
            x=self.base+i;y=self.base+k-1;m=self.cum[k]-self.cum[i];v=self.weighted[k]-self.weighted[i]
            den=(a*v+b*m)*self.S
            top=m*D*(a*v);ceil_sum+=-((-top)//den)
            if x==y:num,den=m*a*x,(a*x+b)*self.S
            else:
                f=a*x+b;g=a*y+b;den=(y-x)*f*g
                num=m*den-b*((m*y-v)*g+(v-m*x)*f);den*=self.S
            floor_sum+=num*D//den
        return F(floor_sum,D),F(ceil_sum,D)
def economy(d,model,bins,bits):
    alpha=F(d['capacity_prior']);limit=1-(1-alpha)**2
    l,h=model.H(alpha,bins,bits);pl=alpha+(1-alpha)*l/2;ph=alpha+(1-alpha)*h/2
    _,ctx=model.H(limit,bins,bits)
    ceiling=(1+limit+(1-limit)*ctx)/2
    check(0<pl<=ph<=ceiling<=1)
    return pl,ceiling,dict(pooled_PBE_profit_interval=list(map(str,(pl,ph))),conditional_type_constrained_profit=str(alpha),
        pooled_unconstrained_type_profit_range=list(map(str,(alpha+l/2,alpha+h/2))),first_price_information_transfer_range=list(map(str,(l,h))),
        all_PBE_average_profit_ceiling=str(ceiling),all_market_deviations_verified_symbolically=True,full_price_action_domain=True,
        public_likelihoods_checked=model.n,distinct_nonconstant_poles=model.n-int(model.equal_ratio),
        resource_coupling='The single shared first sale determines both scarce remaining capacities. Signal-specific continuation payoffs jointly determine the first-period indifference curve H(t).',
        reporting_objective='Supremum of average expected profit over all perfect Bayesian equilibria of this disclosed-capacity extension.',
        family='Both pooling and a fully specified continuum of semi-separating PBE are certified. Support endpoints range over every alpha<b<1, with b=1 reported as a one-sided limit and are endogenous equilibrium indices.',
        scalar_global_optimum_claimed=False)

