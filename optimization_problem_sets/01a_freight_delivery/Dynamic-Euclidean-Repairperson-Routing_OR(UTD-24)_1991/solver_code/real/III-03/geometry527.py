def enclosure(case):
 from fractions import Fraction as F
 from math import isqrt,factorial
 g=case['geometry']
 def atan_bounds(x):
     a=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(16))
     return a,a+x**33/33
 a,b=atan_bounds(F(1,5))
 c,d=atan_bounds(F(1,239))
 pi=(16*a-4*d,16*b-4*c)
 lat=(g['north']+g['south'])/360
 assert 0<lat*pi[0]<lat*pi[1]<1
 def cos_sum(x,n):return sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(n+1))
 cosine=(cos_sum(lat*pi[1],9),cos_sum(lat*pi[0],8))
 base=g['sphere_radius_km']/(180*case['travel_km_per_hour'])
 width=[base*(g['east']-g['west'])*pi[k]*cosine[k] for k in (0,1)]
 height=[base*(g['north']-g['south'])*pi[k] for k in (0,1)]
 N=256
 scale=10**12
 def quadrature(pair,upper):
     # Each coordinate is normalized to [0,1]. Pair differences have PDF 2(1-t).
     if pair:
         mass=[2*(N-j)-1 for j in range(N)]
         frac=[F(3*(N-j)-2,3*m) for j,m in enumerate(mass)]
     else:
         mass=[1]*N
         frac=[F(1,2)]*N
     if upper:
         weights=[F(0)]*(N+1)
         for j,(w,f) in enumerate(zip(mass,frac)):
             weights[j]+=w*(1-f)
             weights[j+1]+=w*f
         den=3 if pair else 2
         weights=[int(r*den) for r in weights]
         assert sum(weights)==den*sum(mass)
         coords=[F(i,N) for i in range(N+1)]
         convert=lambda q:q.__ceil__()
     else:
         coords=[(i+r)/N for i,r in enumerate(frac)]
         weights=mass
         convert=lambda q:q.__floor__()
     div=1 if pair else 2
     # Reduce expensive trig rational intervals to scaled sides once.
     wx=F(convert(width[int(upper)]*scale/div),scale)
     wy=F(convert(height[int(upper)]*scale/div),scale)
     xs=[convert(wx*t*scale)**2 for t in coords]
     ys=[convert(wy*t*scale)**2 for t in coords]
     n=sum(w1*sum(w2*(isqrt(x+y)+int(upper)) for y,w2 in zip(ys,weights)) for x,w1 in zip(xs,weights))
     return F(n,sum(weights)**2*scale)
 m0,m1=[quadrature(False,u) for u in (False,True)]
 q0,q1=[quadrature(True,u) for u in (False,True)]
 m2=(width[1]**2+height[1]**2)/12
 hist=case['potholes_per_order_histogram']
 assert sum(hist.values())==case['jobs']==152 and sum(int(k)*n for k,n in hist.items())==667
 mu=F(case['arrivals_per_hour'])
 def mark(k):return F(case['hours_per_job_setup'])+int(k)*F(case['hours_per_pothole'])
 s,s2=[sum(v*mark(k)**j for k,v in hist.items())/152 for j in [1,2]]
 rho=mu*s
 assert 0<rho<1
 res=mu*s2/2
 lower=s+res+(1-rho)*m0+rho*q0
 cycle_load=mu*(s+2*m1)
 assert cycle_load<1
 upper=s+m1+mu*(s2+4*m1*s+4*m2)/(2*(1-cycle_load))
 return s,s2,m0,m1,q0,q1,m2,lower,upper
