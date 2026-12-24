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
pid='P0445';d,a=load(pid)
C,B,D=d['inverse_demand_coefficients'];assert min(C,B,D)>0
Q=d['inventory'];T=d['arrival_rate']*d['horizon'];H=T+1
def sqrtbound(x):
 s=1<<92;l=math.isqrt((x*s*s).__floor__())
 return F(l,s),F(l+1,s)
def rev(x,s):return C*(s-x)+B*(x-x*x)+D*(x-x**3)
r=F(Q,H);p=F(Q,T)
lo,hi=sqrtbound(r)
assert C*(1/(2*sqrtbound(p)[1])-1)+B*(1-2*p)+D*(1-3*p*p)>0
upper=rev(p,sqrtbound(p)[1])*T
K=C/(2*lo**3)+B+D*(1+2*r)
assert lowerexp(F(15))>H
lower=T*rev(r,lo)-K*r*(15-F(T,H))
save_result(pid,down(lower),up(upper),False,'按剩余库存与时间动态定价，二项死亡过程耦合及流体上界','控制率为 min(单期收入最大点，库存/延长一单位的剩余强度时间)。解析保证独立策略性能，未闭合连续最优值。',exact_lower=str(lower),exact_upper=str(upper),K=str(K),proof='proof.md')
