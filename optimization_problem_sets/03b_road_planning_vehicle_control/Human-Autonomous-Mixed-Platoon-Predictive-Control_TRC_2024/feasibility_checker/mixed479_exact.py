"""P0479 registered large-instance feasibility checks."""

from decimal import Decimal, localcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as F
import math
import numpy as np

T=1<<40

def cdiv(a,b):return -((-a)//b)

def normal_enclosure():
    def atan(x,n):
        return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n))
    pl=16*atan(F(1,5),16)-4*atan(F(1,239),17);pu=16*atan(F(1,5),17)-4*atan(F(1,239),16)
    # Tight endpoints are certified by the alternating series below, not
    # assumed decimal approximations. The two truncations bound opposite sides.
    lo,hi=F(16448536269514727,10**16),F(16448536269514728,10**16)
    def density(q,n):
        return sum((-1)**i*q**(2*i+1)/(2**i*math.factorial(i)*(2*i+1)) for i in range(n))
    if not (density(lo,31)**2<F(9,20)**2*2*pl and density(hi,30)**2>F(9,20)**2*2*pu):
        raise ArithmeticError('Cannot enclose the Gaussian quantile')
    return lo,hi

def kernel_box(x,p):
    dx,dy=x[0]-p[0],x[1]-p[1]
    exponent=-(4*dx*dx-2*dx*dy+8*dy*dy)/31
    # L inverse is [[8,-2],[-2,16]]/31. Decimal.exp is correctly
    # rounded; an outward neighbor covers the transcendental rounding error.
    with localcontext() as ctx:
        ctx.prec=44;ctx.rounding=ROUND_FLOOR
        z=Decimal(exponent.numerator)/Decimal(exponent.denominator);lo=(z.exp().next_minus()*T/64).to_integral_value(rounding=ROUND_FLOOR)
        ctx.rounding=ROUND_CEILING
        z=Decimal(exponent.numerator)/Decimal(exponent.denominator);hi=(z.exp().next_plus()*T/64).to_integral_value(rounding=ROUND_CEILING)
    return max(0,int(lo)),min(T//64,int(hi))

def interval_dot(weights,bounds):
    lo=hi=0
    for w,(a,b) in zip(weights,bounds):
        if w<0:a,b=b,a
        lo+=w*a;hi+=w*b
    return lo,hi

class Posterior:
    def __init__(self,d):
        g=d['gp']
        if g['L']!=[[4,.5],[.5,2]] or g['signal']!=1/64 or g['noise']!=1/32 or d['quantile_probability']!='0.95':raise ValueError('Unsupported Gaussian training parameters')
        self.p=[tuple(map(F,p)) for p in g['training']];self.n=len(self.p);self.A=[]
        for i,x in enumerate(self.p):
            row=[]
            for j,p in enumerate(self.p):
                l,h=kernel_box(x,p);q=T//32 if i==j else 0;row.append((l+q,h+q))
            self.A.append(row)
        mid=np.array([[(u+v)/(2*T) for u,v in line] for line in self.A]);self.inv=np.linalg.inv(mid)
        self.fit=[int(round(b*T)) for b in self.inv@np.array(g['residual'])]
        err=0
        for line,y in zip(self.A,g['residual']):
            v=int(F(y)*T*T);l,h=interval_dot(self.fit,line);err+=max(abs(l-v),abs(h-v))
        self.err=cdiv(32*err,T)
        self.quant=normal_enclosure()

    def predict(self,x):
        k=[kernel_box(x,p) for p in self.p];mean=interval_dot(self.fit,k);e=self.err*sum(h for l,h in k)
        # The kernel Gram matrix is positive semidefinite, so A>=noise*I.
        # Evaluate the variational quadratic at a rational approximate solve z.
        z=[int(round(v*T)) for v in self.inv@np.array([(l+h)/(2*T) for l,h in k])]
        Az=[interval_dot(z,j) for j in self.A];quad=interval_dot(z,Az);kz=interval_dot(z,k)
        res=0
        for (ql,qh),(al,ah) in zip(k,Az):res+=max(abs(ql*T-ah),abs(qh*T-al))**2
        signal=T**3//64
        # Upper bound on k'A^-1k also includes ||k-Az||² / noise.
        varlo=max(0,signal-2*T*kz[1]+quad[0]-cdiv(32*res,T))
        varhi=min(signal,signal-2*T*kz[0]+quad[1])
        if not varlo<=varhi:raise ValueError('Invalid conditional variance interval')
        return F(mean[0]-e,T*T),F(mean[1]+e,T*T),F(varlo,T**3),F(varhi,T**3)

def human(d,tail,den,post=None):
    post=post or Posterior(d);qlo,qhi=post.quant
    u=[F(v,64) for v in d['av_history']]+([F(v) for v in tail] if den is None else [F(int(v),den) for v in tail])
    h=[F(v,64) for v in d['hv_history']];b=list(map(F,d['gp']['b']));c=list(map(F,d['gp']['c']))
    slack=F(d['human_extra_ticks'],256);mean_l=mean_h=vl=vh=F(0);worst=None;rejected=0;unsafe=0
    for t in range(d['horizon']):
        k=t+4;h.append(sum(b[j]*u[k-1-j]-c[j]*h[k-1-j] for j in range(4)))
        l,r,g,G=post.predict((h[k-1],u[k-1]))
        mean_l+=(h[k]-u[k]+l)/4;mean_h+=(h[k]-u[k]+r)/4;vl+=g/16;vh+=G/16
        space=slack-mean_h;quantity=space**2-qhi**2*vh
        if space<0 or quantity<0:rejected+=1
        high=slack-mean_l
        if high<0 or high**2<qlo**2*vl:unsafe+=1
        score=float(space)-float(qhi)*math.sqrt(float(vh))
        if worst is None or score<worst:worst=score
    return dict(all_stages_certified=rejected==0,uncertified_stages=rejected,certainly_violated_stages=unsafe,
                stages=d['horizon']+1,minimum_margin_approx=worst,training_residual_l1_coefficient_error_ticks=post.err,
                normal_quantile_lower=str(qlo),normal_quantile_upper=str(qhi))
