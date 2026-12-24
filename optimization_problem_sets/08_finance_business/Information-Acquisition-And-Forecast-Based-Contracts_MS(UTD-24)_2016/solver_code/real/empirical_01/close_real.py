import sys,json,math,hashlib
from fractions import Fraction as F
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
PINS={'P0472-real': '5047de52b48dcfe29ba438ec0cf6e89feca7eb32faba80bcf4f3c8494683cd01'}
MODEL={'P0472-real': '47fd9af48a0eea73ae5f3ecc4cfae3f59d6cb2f2b90ed136ef970ed3b50380a3'}
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def fixed(y,n):
 a,b=divmod(abs(y),10**n)
 return ('-'if y<0 else '')+str(a)+'.'+str(b).zfill(n)
def outward(v,n=17):
 return [fixed(math.floor(v[0]*10**n),n),fixed(math.ceil(v[1]*10**n),n)]
Q=10**65
def ceildiv(a,b):return -((-a)//b)
def val(a):
 if isinstance(a,I):return a
 x=F(a)*Q
 return I(math.floor(x),math.ceil(x))
class I:
 def __init__(self,l,h):
  assert type(l)==type(h)==int and l<=h
  self.l,self.h=l,h
 def __add__(self,b):
  b=val(b);return I(self.l+b.l,self.h+b.h)
 __radd__=__add__
 def __neg__(self):return I(-self.h,-self.l)
 def __sub__(self,b):return self+(-val(b))
 def __rsub__(self,b):return val(b)+(-self)
 def __mul__(self,b):
  b=val(b);v=[x*y for x in (self.l,self.h) for y in (b.l,b.h)]
  return I(min(v)//Q,ceildiv(max(v),Q))
 __rmul__=__mul__
 def inv(self):
  assert self.l>0
  return I(Q**2//self.h,ceildiv(Q**2,self.l))
 def __truediv__(self,b):return self*val(b).inv()
 def __rtruediv__(self,b):return self.inv()*val(b)
 def __pow__(self,n):
  assert type(n)==int and n>=0
  x=val(1)
  for _ in range(n):x=x*self
  return x
 def sqrt(self):
  assert self.l>=0
  return I(math.isqrt(self.l*Q),math.isqrt(self.h*Q)+1)
 def frac(self):return F(self.l,Q),F(self.h,Q)
def hull(a,b):return I(min(a.l,b.l),max(a.h,b.h))
def inv_sqrt_2pi():
 # Machin identity and the alternating arctangent expansion.
 def at(d):
  x=sum(F((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(64))
  return hull(val(x),val(x+F(1,129*d**129)))
 return (2*(16*at(5)-4*at(239))).sqrt().inv()
def gaussian(t,rho):
 # t is a point interval. Integrate the Taylor series for exp(-u^2/2)
 # from zero to t. Even and odd partial sums bracket the exponential
 # pointwise, by the signed Taylor remainder, including before the terms
 # decrease. Use 360 terms and exact outward operations.
 assert 0<t.l and t.h<=11*Q and t.h-t.l<10**12
 p=-t*t/2;term=val(1);mass=val(1);density=val(1)
 for j in range(1,361):
  term=term*p/j
  if j==360:break
  mass=mass+term/(2*j+1);density=density+term
 integr=hull(mass,mass+term/721)
 cdf=F(1,2)+rho*t*integr;pdf=rho*hull(density,density+term)
 assert Q//2<cdf.l<=cdf.h<Q and 0<pdf.l<=pdf.h<Q//2
 assert cdf.h-cdf.l<10**34 and pdf.h-pdf.l<10**34
 return cdf,pdf
def gaussian_range(h,rho):
 # For positive t, Phi increases and phi decreases.
 c1,f1=gaussian(I(h.h,h.h).inv(),rho)
 c2,f2=gaussian(I(h.l,h.l).inv(),rho)
 return hull(c1,c2),hull(f1,f2)
MENU_THEOREM=[
 'Let A be the prior variance, B the independent noise variance, s the posterior standard deviation ratio, r=sqrt(A*(1-s^2)), and Y=mu+r Z for standard normal Z.',
 'Truthful IC1 makes U(y)=a(y)y+a(y)^2/2+beta(y) the supremum of all reporting lines. Hence U is convex and a(y) is a nonnegative subgradient. Every finite-value menu inducing 0<r<sqrt(A) has d E[U(mu+rZ)]/dr=E[Z a(Y)]. Convex difference quotients are dominated by integrable secants at two nearby radii by global IC2. Convex functions are differentiable almost everywhere, and Y has a density.',
 'At an interior precision IC2 therefore requires E[Z a(Y)]=m=r/(A s^3). The producer loses D=E[(a(Y)-1)^2]/2 plus nonnegative IR rent relative to the unrestricted effort surplus. At s=1 the same lower bound on D with m=0 is zero.',
 'For m>0 the unique h>0 solving h Phi(1/h)=m gives a=(1+h Z)_+. This minimizes D even dropping monotonicity, by pointwise minimization of (a-1)^2/2-hZa over a>=0. The derivative of h Phi(1/h) is Phi(1/h)-phi(1/h)/h>0, and its range is (0,infinity).',
 'The resulting D(m)=(1-Phi(1/h)+h^2 Phi(1/h)-h phi(1/h))/2 has derivative h by the equality-constrained dual. The cost C(s)=1/s-1+rho sqrt(A s^2+B)+D(m(s)) has derivative -1/s^2+rho A s/sqrt(A s^2+B)-(3-2s^2)/(A s^7 Phi(1/h)).',
 'This derivative is strictly increasing on (0,1). The first two terms increase, m and h decrease, Phi(1/h) increases, and (3-2s^2)/s^7 strictly decreases and stays positive. The certified sign change gives the unique global cost minimum, including the uninformative endpoint by continuity.',
 'Implementation at this root: k=h/r, a(y)=(1+k(y-mu))_+, U(y)=a(y)^2/(2k)+b0, beta(y)=U(y)-y*a(y)-a(y)^2/2. Set b0=1/s-1-((1+h^2)Phi(1/h)+h phi(1/h))/(2k) to bind IR. The convex U has derivative a, so IC1 holds for all reports.',
 'For an alternative radius z>0, the seller net payoff derivative divided by z is k Phi(1/(k z))-1/(A*(1-z^2/A)^(3/2)). It strictly decreases and vanishes precisely at r. This proves global IC2 without any tie-breaking assumption. The menu attains the global upper bound mu+1/2-C(s).'
]
def menu(c,w=None):
 mu,A,B=(F(str(c[x]))for x in ('mu_theta','sigma_theta2','sigma_eps2'))
 assert A>0 and B>0 and (c['c'],c['c_prime'],c['v'])==(1,1.5,.5)
 assert c['acquisition_cost']=='Gamma(s)=1/s-1, 0<s<=1'
 rho=inv_sqrt_2pi()
 # Initial guesses for the two scalar roots. These floats cannot certify
 # either endpoint, and are not used on the verification path.
 def suggestion(s):
  t=(1-s*s)**.5/(math.sqrt(float(A))*s**3)
  lo=t;hi=2*t
  for _ in range(65):
   h=(lo+hi)/2
   if h*.5*math.erfc(-1/(math.sqrt(2)*h))<t:lo=h
   else:hi=h
  h=(lo+hi)/2
  return h,-1/s**2+float(A)*s/math.sqrt(2*math.pi*(float(A)*s*s+float(B)))-(3-2*s*s)*h/(float(A)*s**7*t)
 if w is None:
  l=.5;u=.97
  for _ in range(65):
   s=(l+u)/2
   if suggestion(s)[1]<0:l=s
   else:u=s
  center=F(str((l+u)/2));r=F(1,10**13)
  brackets=[]
  for x in (center-r,center+r):
   h0=F(str(suggestion(float(x))[0]));padding=F(1,10**14)
   brackets.append([str(x),str(h0-padding),str(h0+padding)])
  w=dict(brackets=brackets)
 def point(row):
  ss,hh0,hh1=map(F,row)
  assert 0<ss<1 and 0<hh0<hh1
  s=val(ss);r=(A*(1-s*s)).sqrt();m=r/(A*s**3)
  h0=val(hh0);h1=val(hh1)
  p0,_=gaussian_range(h0,rho);p1,_=gaussian_range(h1,rho)
  assert (h0*p0).h<m.l and (h1*p1).l>m.h
  h=hull(h0,h1);P,_=gaussian_range(h,rho)
  slope=-1/(s*s)+rho*A*s/(A*s*s+B).sqrt()-(3-2*s*s)/(A*s**7*P)
  return s,h,slope
 low,high=map(point,w['brackets'])
 assert low[0].h<high[0].l and low[2].h<0<high[2].l
 s=hull(low[0],high[0]);h=hull(low[1],high[1])
 P,pdf=gaussian_range(h,rho);r=(A*(1-s*s)).sqrt();k=h/r
 D=(1-P+h*h*P-h*pdf)/2;cost=1/s-1+rho*(A*s*s+B).sqrt()+D
 b0=1/s-1-((1+h*h)*P+h*pdf)/(2*k)
 y=mu+F(1,2)-cost
 result=dict(brackets=w['brackets'],precision=outward(s.frac()),k=outward(k.frac()),b0=outward(b0.frac()),
   derivative=[outward(t[2].frac(),22)for t in (low,high)],theorem=MENU_THEOREM)
 return y.frac(),result
QUEUE_THEOREM=[
 'Native n=1 uses the empirical independent exponential arrival and potential-service clocks. Service rates factor as mu_i beta_k, sum_k beta_k=1. Let b_i be the effort allocated to class i weighted by beta_k. The departure intensity is mu_i b_i. The registered effort constraints are per server, so two servers may both work on a nonempty class.',
 'For each set S={fast} and S={fast,slow}, define Y_S=sum X_i/mu_i, rho_S=sum lambda_i/mu_i, b_S=sum b_i over S. Let k>0 be the unique root of g/k+sum lambda_i/(k+mu_i)=1, with g>0 the discount. The left side strictly decreases from infinity to zero.',
 'Use the bounded test function f_S=product (mu_i/(mu_i+k))^X_i. For any adapted allocation its discounted generator satisfies (g-L)f_S=k(1-b_S)f_S. Starting empty and integrating gives E integral exp(-gt)*(1-b_S)dt >= 1/k since f_S<=1 and b_S<=1.',
 'The linear workload has drift rho_S-b_S, starts at zero and is dominated by the arrival-only process. Therefore E integral exp(-gt)*Y_S dt >= (rho_S-1)/g^2+1/(g*k). Equality holds whenever the entire capacity is given to S while S is nonempty, since then (1-b_S)f_S=1-b_S.',
 'Use strict priority: allocate both servers to the faster class whenever it is nonempty, otherwise to the other nonempty class, and idle only in the empty state. Both bounds hold with equality. This is adapted and admissible under equations 2.2 through 2.6. No Brownian limit or one-server-per-customer restriction is used.',
 'Since X_fast+X_slow = mu_slow*Y_all + (mu_fast-mu_slow)*Y_fast, the two simultaneous equalities prove global optimality, even among history-dependent effort allocations.'
]
def certify(key,path,w=None):
 pin=PINS[key];model=MODEL[key]
 assert __debug__ and digest(path)==pin and digest(Path(__file__).resolve().parent/'close_sources'/key[:5]/'model.tex')==model
 c=json.loads(path.read_bytes())
 s='max'
 endpoints,proof=menu(c,w)
 l,u=endpoints;assert 0<l<u and u-l<F(1,10**10)
 # Decimal endpoints are exact outward enclosures; no false equality.
 a,b=outward(endpoints,16)
 return dict(problem_id=key[:5],sense=s,instance_sha256=pin,model_sha256=model,
    objective=float((l+u)/2),lower_bound=a,upper_bound=b,replay=True,independently_checked=True,
    proof='analytic_global_optimum',global_proof=True,evidence=proof,
    method='Unique-root analytical global optimum with rational verification of root brackets and objective enclosures')
def main():
 if sys.argv[1]=='--verify':
  key,p,f=sys.argv[2:];report=json.loads(Path(f).read_bytes())
  assert report==certify(key,Path(p),report['evidence'])
  print(json.dumps(dict(ok=True,sha256=digest(Path(f)),proof=report['proof'])))
 else:
  key,p,f,seconds=sys.argv[1:];assert float(seconds)>0
  answer=certify(key,Path(p))
  assert answer==certify(key,Path(p),answer['evidence'])
  tmp=Path(f).with_suffix('.analytic.tmp');tmp.write_text(json.dumps(answer,allow_nan=False));tmp.replace(f)
  print(key,answer['lower_bound'],answer['upper_bound'],flush=True)
if __name__=='__main__':main()
