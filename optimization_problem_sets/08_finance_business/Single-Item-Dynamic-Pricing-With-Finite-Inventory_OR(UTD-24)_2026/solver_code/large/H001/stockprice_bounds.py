"""Exact-rational revenue bounds for two independently specified continuous online pricing models."""
from bisect import bisect_right
from fractions import Fraction as F
import math


TICKS=2**18
MONEY=2**18
WEIGHT=2**54
METHOD='continuous_stock_price_revenue_bounds'


def rate(d,tick):
    z=F(int(tick),TICKS)
    return z


def price(d,tick):
    a=rate(d,tick)
    if not 0<a<=1:raise ValueError('The quoted positive-demand price must be admissible')
    knots=d['quantile_prices'];n=len(knots)-1;k=min(n-1,int(a*n))
    return F(knots[k])+(a*n-k)*(knots[k+1]-knots[k])


def demand_tick(d,a):
    a=max(F(0),min(F(1),F(a)))
    return int(a*TICKS)


def upper(d):
    """Price every seat at a single nonnegative shadow value and all admissible
    sales intensities independently. The compensator gives E[sales]<=Q."""
    q=d['inventory'];m=d['arrival_rate']*d['horizon']
    values=d['quantile_prices'];N=len(values)-1;target=F(q,m)
    def dual(c):
        best=F(0);ties=[F(0)]
        for k in range(N):
            slope=N*(values[k]-values[k+1]);intercept=values[k]+F(k*slope,N)
            a=max(F(k,N),min(F(k+1,N),(intercept-c)/(2*slope)))
            value=a*(intercept-slope*a-c)
            if value>best:best=value;ties=[a]
            elif value==best:ties.append(a)
        return c*q+m*best,ties,best
    lo=F(0);hi=F(values[0]);best=None
    for _ in range(48):
        c=(lo+hi)/2;bound,contacts,h=dual(c)
        if best is None or bound<best[0]:best=bound,c,h
        if min(contacts)>target:lo=c
        elif max(contacts)<target:hi=c
        else:break
    choices=set(demand_tick(d,a) for v in (lo,hi) for a in dual(v)[1])
    return best[0],dict(shadow_price=str(best[1]),rate_intercept=str(best[2]),contact_ticks=sorted(choices))


class Poisson:
    """Mode-centered integer enclosures of Poisson probabilities, normalized with both tail bounds."""
    def __init__(self,mean,radius):
        if mean<=0 or not 2<=radius<=32:raise ValueError('Positive Poisson rate and valid audit radius required')
        num,den=mean.numerator,mean.denominator;m=num//den
        width=radius*(math.isqrt(m+1)+1)+3
        lo=max(0,m-width);hi=m+width;self.lo=lo;self.hi=hi
        low=[0]*(hi-lo+1);high=low.copy();low[m-lo]=high[m-lo]=WEIGHT
        for k in range(m,lo,-1):
            z=k-lo;low[z-1]=low[z]*k*den//num;high[z-1]=(high[z]*k*den+num-1)//num
        for k in range(m,hi):
            z=k-lo;b=(k+1)*den;low[z+1]=low[z]*num//b;high[z+1]=(high[z]*num+b-1)//b
        prior=F(high[0]*lo*den,num-(lo-1)*den) if lo else F(0)
        after=F(high[-1]*num*(hi+2),(hi+1)*((hi+2)*den-num))
        self.z=sum(high)+math.ceil(prior)+math.ceil(after)
        self.lower=low;self.mass=[0];self.work=[0]
        for k,x in enumerate(low,lo):
            self.mass.append(self.mass[-1]+x);self.work.append(self.work[-1]+k*x)

    def truncated_units(self,cap):
        j=max(0,min(len(self.lower),cap-self.lo+1))
        return self.work[j]+cap*(self.mass[-1]-self.mass[j])


def evaluate(d,frac,tick,alternatives,radius,decisions=None):
    """Price once initially, then select the second price from the observed sales count.
    Other observations receive the boundary fallback. Omitted probability earns nonnegative revenue."""
    total=d['arrival_rate']*d['horizon'];q=d['inventory'];frac=F(frac)
    if not 0<frac<1 or not 0<tick<=TICKS or not alternatives or any(not 0<x<=TICKS for x in alternatives):raise ValueError('Invalid policy')
    first=Poisson(total*frac*rate(d,tick),radius);p=price(d,tick);ls=first.lower
    caps=[max(0,q-k) for k in range(first.lo,first.hi+1)]
    pay=[-1]*len(ls);actions=[0]*len(ls)
    if decisions is not None and (len(decisions)!=len(caps) or any(not 0<=x<len(alternatives) for x in decisions)):raise ValueError('Invalid observation policy')
    fixed=d['problem']=='P0466'
    if fixed and decisions is not None and len(set(decisions))!=1:raise ValueError('Policy must use current inventory and time only')
    fixed_best=None
    for h,x in enumerate(alternatives):
        if fixed and decisions is not None and h!=decisions[0]:continue
        mass=Poisson(total*(1-frac)*rate(d,x),radius);value=price(d,x);num=value.numerator*MONEY;den=value.denominator*mass.z
        if fixed:
            stage=[num*mass.truncated_units(left)//den for left in caps]
            score=sum(w*e for w,e in zip(ls,stage))
            if fixed_best is None or score>fixed_best:fixed_best=score;pay=stage;actions=[h]*len(ls)
            continue
        for j,left in enumerate(caps):
            if decisions is not None and decisions[j]!=h:continue
            earned=num*mass.truncated_units(left)//den
            if earned>pay[j]:pay[j]=earned;actions[j]=h
    if min(pay)<0:raise ValueError('Missing price in policy')
    best=sum(w*(p.numerator*MONEY*min(q,k)//p.denominator+earn) for k,w,earn in zip(range(first.lo,first.hi+1),ls,pay))
    return F(best,first.z*MONEY),actions,dict(observed_first_min=first.lo,observed_first_max=first.hi,radius=radius,
                   second_price_choices_used=len(set(actions)),first_omitted_mass_upper=str(1-F(sum(ls),first.z)))
