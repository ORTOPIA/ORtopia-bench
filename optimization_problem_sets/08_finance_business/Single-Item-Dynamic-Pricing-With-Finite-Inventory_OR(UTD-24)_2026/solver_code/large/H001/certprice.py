from utils154 import *
import math
def upperexp(x):
 # x strictly between -1 and 1
 assert abs(x)<1
 return sum(x**j/F(math.factorial(j))for j in range(19))+2*abs(x)**19/F(math.factorial(19))
def lowerexp(x,N=70):
 assert x>0
 return sum(x**j/F(math.factorial(j))for j in range(N+1))
def down(x):return float(np.nextafter(float(x),-np.inf))
def up(x):return float(np.nextafter(float(x),np.inf))
pid='P0466';d,a=load(pid)
rates=d['quantile_prices'];N=len(rates)-1
l=F(7,N);h=F(9,N)
c=(h*rates[9]-l*rates[7])/(h-l);beta=h*(rates[9]-c)
for i in range(N):
 slope=N*(rates[i]-rates[i+1]);assert slope>0
 b=rates[i]+F(i*slope,N)
 rate=min(F(i+1,N),max(F(i,N),(b-c)/(2*slope)))
 assert (b-slope*rate-c)*rate<=beta
T=d['arrival_rate']*d['horizon'];Q=d['inventory'];r=F(Q,T);assert 0<l<r<h<1 and c>0 and beta>0
def risk(theta,fast,slow):
 k=upperexp(theta)-1
 decay=r*theta-k*fast
 other=k*slow-r*theta
 assert decay>0 and other>0
 # E exp(theta X) <= 1 + other/decay; E exp(theta X^+) <= 2 + other/decay
 limit=2+other/decay
 for t in range(1,500):
  if lowerexp(abs(theta)*t)>limit:return t
 raise RuntimeError
plus=risk(F(1,3),l,h)
minus=risk(F(-1,24),h,l)
upper=Q*c+T*beta
lower=upper-minus*c-plus*(max(rates[7],rates[9])-c)
save_result(pid,down(lower),up(upper),False,'两档接触价格的库存反馈，指数矩控制售罄和剩余库存','对 24 段原收入函数逐段验证公切线。越过目标轨迹时报低成交率，否则报高成交率。',exact_lower=str(lower),exact_upper=str(upper),prices=[rates[7],rates[9]],positive_error=plus,negative_error=minus,shadow_price=str(c),proof='proof.md')
