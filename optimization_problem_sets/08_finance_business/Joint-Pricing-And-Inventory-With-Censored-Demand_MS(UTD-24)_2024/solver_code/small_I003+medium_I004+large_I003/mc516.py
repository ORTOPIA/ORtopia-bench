from fractions import Fraction as F
def down(x,s=10**10):return F((x*s)//1,s)
def up(x,s=10**10):return -down(-x,s)
def solve516(a):
 T=a['periods'];b=a['lost'];h=a['holding'];probes=[];out516={}
 assert a['continuous_price_interval']==[1,7] and a['stock_cap']==6 and b+h>=F('2.55')
 for i,theta in enumerate(a['high_probabilities']):
  g=6*(theta-F(1,2));assert -F(3,5)<=g<=0
  def cdf(z):return (1-g)*z/3+g*z*z/9
  def L(z):return (1-g)*z*z/6+g*z**3/27
  def optp(z):return 4+z-L(z)
  def der(z):return optp(z)*(1-cdf(z))+b-(b+h)*cdf(z)
  def f(z):return optp(z)**2/2+b*(z-3*theta)-(b+h)*L(z)
  def calc(p,y):
   z=y-4+p/2
   assert 0<=z<=3 and 1<=p<=7 and 0<=y<=6
   return T*(p*(4-p/2+z-L(z))+b*(z-3*theta)-(b+h)*L(z))
  l=F(0);u=F(3)
  assert der(l)>0>der(u)
  for _ in range(80):
   z=(l+u)/2
   if der(z)>0:l=z
   else:u=z
  assert der(l)>=0>=der(u)
  # upper bound from decreasing derivative and its left tangent
  hi=up(T*(f(l)+(u-l)*der(l)))
  p=down(optp(l));y=down(4-p/2+l)
  assert down(p)==p and down(y)==y
  lo=down(calc(p,y))
  assert lo<=hi and hi-lo<F(1,10**8)
  probes.append((p,y))
  out516[str(i)]={'price':float(p),'order_up_to':float(y),'lower_bound':float(lo),'upper_bound':float(hi),'z':list(map(str,[l,u]))}
 return out516
