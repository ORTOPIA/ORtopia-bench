"""Robust upper bound for the normalized rank relaxation of P0500-real."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, ceil, prod, factorial, isqrt
import json

PI_LO = Q('3.14159265358979323846264338327950')
PI_HI = PI_LO + Q(1,10**32)
GRID = 32
PREC = 10**25
def down(x, digits=10):
    return (x*10**digits).__floor__()/10**digits
def up(x, digits=10):
    return (x*10**digits).__ceil__()/10**digits
def floorq(x):
    return Q((x*PREC).__floor__(),PREC)
def ceilq(x):
    return -floorq(-x)
def radius(v):
    return (Q(isqrt(int(PREC**2/(v*PI_HI))), PREC),
            Q(isqrt(int(PREC**2/(v*PI_LO))) + 1, PREC))
def ln(x, upper=False):
    # Correctly rounded Decimal division and natural log with adjacent outward numbers.
    with localcontext() as ctx:
        ctx.prec=48
        d=Decimal(x.numerator)/Decimal(x.denominator)
        return Q(d.next_plus().ln().next_plus() if upper else d.next_minus().ln().next_minus())


@lru_cache(None)
def fint(n):
    if n==0:return Q(1)
    return fint(n-1)*2*n/(2*n+1)


SHIFT=64
ORDER=16
@lru_cache(None)
def f(x):
    # f(x)=integral_0^1 (1-t^2)^x dt. Shift before Newton interpolation.
    x=Q(x)
    if x.denominator==1:return fint(int(x)),fint(int(x))
    N=int(x)+SHIFT
    u,v=x.numerator,x.denominator
    denom=prod(2*(u+k*v) for k in range(1,SHIFT+1))
    numer=prod(2*(u+k*v)+v for k in range(1,SHIFT+1))
    def evaluate(base):
        # Delta^i f(base) = f(base) (-1)^i (1/2)_i / (base+3/2)_i.
        # Horner form for terms binom(x+SHIFT-base,i) * Delta^i f(base).
        p=q=1
        dx=u+(SHIFT-base)*v
        for i in range(ORDER-1,0,-1):
            q*=v*i*(2*base+2*i+1)
            p=q+p*((i-1)*v-dx)*(2*i-1)
        return fint(base)*Q(numer*p,denom*q)
    lo=floorq(evaluate(N-1))
    hi=ceilq(evaluate(N))
    assert 0<lo<=hi<1 and hi-lo<Q(1,10**16)
    return lo,hi

@lru_cache(None)
def divided(s,x):
    # [x f(x)-s f(s)]/(x-s). Positive and decreasing, including at x=s.
    if x==s:
        eps=Q(1,10**8)
        return divided(s,s+eps)[0],divided(s,s-eps)[1]
    if x<s:
        return divided(x,s)
    a,b=f(s)
    c,d=f(x)
    l=floorq((x*c-s*b)/(x-s))
    h=ceilq((x*d-s*a)/(x-s))
    assert 0<l<=h<1
    return l,h

@lru_cache(None)
def area(s,a,b):
    # Boole quadrature of the Stieltjes divided difference.
    assert b>a>=s
    n=max(1,ceil(24*(b-a)/(1+a)))
    step=(b-a)/n
    L=U=Q(0)
    for i in range(n):
        x=a+i*step
        vals=[divided(s,x+step*l/4) for l in range(5)]
        c=[7,32,12,32,7]
        lo=step*sum(t*pair[0] for t,pair in zip(c,vals))/90
        hi=step*sum(t*pair[1] for t,pair in zip(c,vals))/90
        ratio=step/(2+2*x+step)
        err=step*Q(1,6)*ratio**6/(1-ratio**2)
        L+=floorq(lo-err)
        U+=ceilq(hi)
    assert 0<L<=U<b-a
    return L,U


def evalpoly(c,x):
    p=Q(0)
    for a in reversed(c):p=p*x+a
    return p

@lru_cache(None)
def stationary(j,s):
    # Common integer data, exact normalized distance at p=s/j.
    # Coefficients via the beta density polynomial rather than a CDF library.
    assert j>s>0
    w=[sum(Q(i-1,j)**(k-1)*(1-Q(i-1,j) if k<i else 1)
           for i in range(k,j+1))/j for k in range(1,j+1)]
    assert sum(w)==1
    terms=[]
    for k in range(1,j+1):
        p=[Q(0)]*k+[Q(comb(j,k)*k*(-1)**t*comb(j-k,t),k+t) for t in range(j-k+1)]
        assert sum(p)==1
        terms.append(p)
    prob=[sum(a*v for a,v in zip(w,col)) for col in zip(*terms)]
    lo=Q(0);hi=Q(1)
    for i in range(55):
        mid=(lo+hi)/2
        if evalpoly(prob,mid*mid)<s/j:lo=mid
        else:hi=mid
    def mean(r):
        return sum(a*r*evalpoly([c*2*k/(2*k+1) for k,c in enumerate(p)],r*r)
                   /evalpoly(p,r*r) for a,p in zip(w,terms))
    assert evalpoly(prob,lo*lo)<s/j<=evalpoly(prob,hi*hi)
    return floorq(mean(lo)),ceilq(mean(hi)),hi

def zone_info(z):
    m=z['initial_demand']
    A=Q(m,60)
    s=6*A
    j0=int(s)+1
    V=z['volume']
    R,Rhi=radius(V)
    F=fint(j0-1)
    aL,aU=(R*f(s)[0]/F,R*f(s)[1]/F)
    if m==39:
        aL=aU=R*stationary(4,s)[0]+(4-s)/(V*A)
        assert aU<R*f(s)[0]/F
    assert Rhi<6/V
    return m,A,s,j0,V,R,Rhi,aL,aU

def interval_witness(zones):
    # Pointwise over all possible zone states at one common pooling interval.
    rows=[]
    grid={Q(6),Q(14)}
    price=Q(0)
    tail=Q(0)
    for z in zones:
        m,A,s,j0,V,R,Rhi,al,au=zone_info(z)
        price+=A/(2*V)
        tail+=A*au
        opts=[]
        jmax=ceil(14*A+A*V*au)
        for j in range(j0,jmax+1):
            # If integer holds on a set of positive time, p=A*tau/j there.
            d=R*stationary(j,s)[0]
            num=A*(au-d)-(j-s)/V
            assert num<=0
            t=Q(j)/A
            opts.append((j,t,num))
            if t<14:grid.add(t)
        assert (jmax-14*A)/V>=A*au
        # Min slope on each open noninteger cell is at its right limit.
        lam=max(Q(0),max(Q(j)*(au-R*fint(j)/fint(j-1))/(j-s)
                         for j in range(j0,5*m+1)))
        rows.append((z['id'],A,V,lam,opts))
    assert tail<=8*price
    certificate=[]
    cut=sorted(grid)
    for l,u in zip(cut,cut[1:]):
        choices=[]
        for zid,A,V,lam,opts in rows:
            choices.append(max([(A*lam/l,0)]+[(A/V+num/(u-6),j) for j,t,num in opts if t>=u]))
        margin=price-sum(t for t,j in choices)
        assert margin>0
        certificate.append(dict(left_open=str(l),right_closed=str(u),margin=down(margin,13),
                                controlling_integers=[j for t,j in choices]))
    return dict(bins=certificate,tail_margin_at_14=down(8*price-tail,13),
                excess_wait_rate=str(price),noninteger_deficit=[up(r[3],15) for r in rows])

def bracket_y(s,R,al,j0):
    a,b=s,Q(j0)
    F=fint(j0-1)
    assert R*f(s)[0]>al*F
    for _ in range(48):
        x=(a+b)/2
        l,u=f(x)
        t=2*(x-s)+s*al
        if R*x*l/F>=t:a=x
        else:
            assert R*x*u/F<=t
            b=x
    assert s<a<b<j0
    return a,b

@lru_cache(None)
def refined_area(s,a,b):
    # Same positive divided-difference series as in round 002, finer panels.
    n=3
    h=(b-a)/n
    vals=[area(s,a+i*h,a+(i+1)*h) for i in range(n)]
    return sum(l for l,u in vals),sum(u for l,u in vals)

def trajectory(z):
    m,A,s,j0,V,R,Rhi,al,au=zone_info(z)
    H=Q(0);D=Q(0);r=Q(1)
    yl=yu=s
    if m==39:
        yl,yu=bracket_y(s,R,al,j0)
        H=floorq(240-6*ln((m-s)/(yl-s),True))
        _,D,r=stationary(j0,s)
    x=(240-H)/24
    e=ceilq(s+(m-s)/sum(x**i/factorial(i) for i in range(75))**4)
    assert s<e<j0 and 0<=H<240
    fslo,fshi=f(s)
    store=2*(yl-s)
    saves=Q(0)
    for j in range(j0,m+1):
        F=fint(j-1)
        a=max(yu,Q(j-1))
        b=Q(j)
        if j>j0:
            assert ((j-1)*R-s*al)/(j-1-s)<2
        # Integral of min(2,(xR f(x)/F-s alpha)/(x-s)).
        I=R/F*refined_area(s,a,b)[0]
        if a>s:
            c=s*(R*fslo/F-au)
            assert c>0
            I+=c*ln((b-s)/(a-s))
        else:
            # alpha=R*f(s)/F exactly, both enclosures used elsewhere.
            assert m!=39 and j==j0
        store+=floorq(I)
        # Full-radius trajectory. Save only between e and m.
        start=max(e,Q(j-1))
        left=max(Q(j-1),s,Q(int(start*10**13),10**13))
        assert s<=left<=start<b
        J=refined_area(s,left,b)[1]
        c=s*(1-fshi/F)
        save=b-start-J/F+c*ln((b-s)/(start-s),c<0)
        assert save>=0
        saves+=floorq(save)
    low=2*s+720*A/V+240*A*al+store
    assert 5*m-e-H*A>saves
    high=2*e+720*A/V+Rhi*(5*m-e-H*A-saves)+H*(A*Rhi*D+(j0-s)/V)
    assert low<=high and high-low<Q(1,10**7)
    return low,high,dict(id=z['id'],alpha_enclosure=[str(al),str(au)],cutoff=[str(yl),str(yu)],
                         full_radius_savings=str(saves),derivative_integral=str(store),hold_minutes=str(H),
                         hold_count=j0 if H else None,hold_probability=str(s/j0) if H else None,
                         radius_ceiling=str(r),unit_distance_ceiling=str(D),end_upper=str(e),
                         witness_dual_component=down(low,13),upper=up(high,13))


def collect(instance_json):
    data=json.loads(instance_json,parse_float=Q)
    assert data['dimension']==data['norm']==2
    assert data['horizon_minutes']==240 and data['rate_estimation_window_minutes']==60
    zones = data['zones']
    assert [z['initial_demand'] for z in zones]==[39,22,16,13,12,10]
    assert all(z['initial_demand']==z['initial_supply']==z['observed_trip_count'] for z in zones)
    interval_witness(zones)
    costs=[trajectory(z) for z in zones]
    U=up(sum(u for l,u,r in costs),13)
    WL=down(sum(l for l,u,r in costs),13)
    assert WL<U and U-WL<1e-8
    return U
