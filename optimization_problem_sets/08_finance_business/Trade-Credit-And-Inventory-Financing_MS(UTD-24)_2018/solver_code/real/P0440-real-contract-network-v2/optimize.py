from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0440-real-contract-network-v2'
ANSWER=PROJECT/'solutions'/'real'/'P0440-real-contract-network-v2'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0440'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import numpy as np
from intervals import *
from scipy.special import gammaincc,gammainc
import model as checker
data=rd(INPUT)['members']
rows=[r['fields'] for r in data]
o=dict(K=[r['K']for r in rows],alpha_b=rows[0]['alpha_b'],alpha_t=rows[0]['alpha_t'])
n=len(rows)
assert o['alpha_b']==o['alpha_t'];a=float(F(o['alpha_b']))
m=np.array([r['shape']for r in rows]);M=max(m)
c=np.array([float(F(r['c']))for r in rows]);mu=np.array([float(F(r['volume']))for r in rows])
K=np.array([float(F(k)*r['shape']/F(r['volume']))for k,r in zip(o['K'],rows)])
fact=np.array([float(math.factorial(int(r)-1))for r in m])
def S(y):return gammaincc(m,y)
def G(y):return y*S(y)
def f(y):return np.exp(-y)*y**(m-1)/fact
def D(y):return S(y)-y*f(y)
def bi(fn,u):
 l=np.zeros(n)
 for _ in range(55):
  t=(l+u)/2;test=fn(t)>0;l=np.where(test,t,l);u=np.where(test,u,t)
 return (l+u)/2
peak=bi(D,m.copy())
cashq=bi(lambda y:D(y)-c,peak.copy())
Ts=bi(lambda y:G(peak)-(y+K)*S(y),peak.copy())
def data(b):
 ss=S(b);ff=f(b);J=(1-a)*(m*gammainc(m+1,b)+b*ss)+a*b*ss
 phi=ss-a*b*ff
 C=(K+J)/phi-b
 return C,(b+C)*(1+a*(m-b))/phi
def solution():
 b=Ts/10;t=Ts/2;q=cashq.copy()
 for _ in range(31):
  C,W=data(b);ft=f(t);st=S(t);den=st-(t+C)*ft
  nu=(st-a*(t-b)*ft)/den
  q=np.clip(q+(D(q)-c/nu)/((m+1-q)*f(q)),cashq,peak)
  t=np.clip(t+(G(q)-(t+C)*st)/den,0,Ts)
  R=np.zeros(n)
  for j in range(26,0,-1):R=(1+R)*b/(m+j-1)
  b=np.minimum(t,(a*gammainc(m,t)*np.exp(b)*fact/(a*(R+b)+nu*W*S(t)))**(1/(m-1)))
 q=np.where(t>0,q,cashq)
 return q,t,b
q,t,b=solution()
def env(y,eps=1.e-13):return B(lo(y*(1-eps)),hi(y*(1+eps)))
def exact(y):return B(lo(y),hi(y))
cost,ab,capital,scale=exact(c),exact(a),exact(K),exact(mu)/B(m)
def law(y):
 assert np.all((0<=y)&(y<=16))
 ratio=np.ones_like(y);t=np.ones_like(y);r=np.ones_like(y)
 for j in range(1,98):
  t=t*y/j;ratio+=t
  if j<M:r+=np.where(m>j,t,0)
  if j==1:w=t.copy()
  elif j<M:w=np.where(m==j+1,t,w)
 f0=env(w/ratio);S0=env(r/ratio)
 # F/f= y/k + y^2/(k(k+1)) + ... . For m>=2 and 0<=y<=16
 # the omitted terms with at least 99 factors are negligible.
 R=np.zeros_like(y)
 for i in range(97,0,-1):R=(1+R)*y/(m+i)
 R=env(R)
 F1=f0*B(y)*R/B(m)
 F0=F1+f0*B(y)/B(m)
 return S0,f0,F0,F1
def cstat(y):
 s0,f0,F0,F1=law(y);t=B(y);ph=s0-ab*t*f0
 C=capital+((1-ab)*B(m)*F1+ab*t*t*f0+capital*(F0+ab*t*f0))/ph
 W=(C+t)*(1+ab*(B(m)-t))/ph
 return C,W*f0,F0+t*f0
def qb(y):
 s0,f0,_,_=law(y);t=B(y)
 return s0-t*f0,t*s0
def ratio(y,u,C):
 s0,f0,F0,F1=law(y);t=B(y)
 return 1+((1-ab)*t+C+ab*B(u))*f0/(s0-(t+C)*f0),s0,F0
def goal(y,C):
 s0,f0,_,_=law(y)
 return (B(y)+C)*s0
def bound(epochs=55):
 eps=1e-10
 pkl=lo(peak-eps);pkh=hi(peak+eps);cl=lo(cashq-eps);ch=hi(cashq+eps)
 assert max(pkh-m)<0 and min(qb(pkl)[0].l)>0 and max(qb(pkh)[0].u)<0
 assert min((qb(cl)[0]-cost).l)>0 and max((qb(ch)[0]-cost).u)<0
 peakG=B(pkh)*law(pkl)[0]
 isext=capital.l<=peakG.u
 edge=hi(Ts+1.e-8)
 assert min((goal(edge,capital)-peakG).l)>0
 assert np.all((edge<m-1)&(edge<pkl))
 assert max(edge+cstat(edge)[0].u)<90
 assert max(ratio(edge,edge,cstat(edge)[0])[0].u)<3
 ql=cl;qh=pkh
 tl=np.zeros_like(t);th=edge;bl=tl;bh=edge
 for step in range(epochs):
  l,u=cstat(bl)[0],cstat(bh)[0]
  nlo,stlo,Flo=ratio(tl,bl,l);nhi,sthi,Fhi=ratio(th,bh,u)
  # Try moving each face toward the approximate root. Accept exclusively by certified exclusion.
  prob=np.where(step%3==2,.75,.5)
  def box(l,r,mid):
   cc=np.clip(mid,l,r)
   return l*prob+(1-prob)*cc,r*prob+(1-prob)*cc
  w1,w2=box(ql,qh,q)
  ql=np.where((qb(w1)[0]*nlo-cost).l>0,w1,ql)
  qh=np.where((qb(w2)[0]*nhi-cost).u<0,w2,qh)
  ag=qb(ql)[1]
  bg=B(qh)*law(np.minimum(qh,pkl))[0]
  isext=isext&(bg.u>=capital.l)
  w1,w2=box(tl,th,t)
  tl=np.where(goal(w1,u).u<ag.l,w1,tl)
  th=np.where(goal(w2,l).l>bg.u,w2,th)
  bl=np.minimum(bl,th);bh=np.minimum(bh,th)
  w1,w2=box(bl,bh,b)
  _,v1,g1=cstat(w1);_,v2,g2=cstat(w2)
  bl=np.where((ab*(Flo-g1)-nhi*v1*stlo).l>0,w1,bl)
  bh=np.where((ab*(Fhi-g2)-nlo*v2*sthi).u<0,w2,bh)
  if step%10==4:
   print(step,int(isext.sum()),max((qh-ql)[isext]),max((th-tl)[isext]),max((bh-bl)[isext]),flush=True)
  assert all(np.all(l<=r)for l,r in [(ql,qh),(tl,th),(bl,bh)])
 assert not np.any((t>1e-8)&(~isext))
 return (cl,ch),(ql,qh),(tl,th),(bl,bh),isext


# Dual upper bound by exhausting the stationary set of a relaxation.
(cl,ch),(ql,qh),(tl,th),(bl,bh),ext=bound(56)
assert np.all(ext==(t>0))
def interval(ylo,yhi):return B(ylo,yhi)
def Icost(tl,th):
 Slo,_,_,Fl=law(tl);Shi,_,_,Fh=law(th)
 Jl=(1-ab)*B(m)*Fl+B(tl)*Slo
 Jh=(1-ab)*B(m)*Fh+B(th)*Shi
 return B(Jl.l,Jh.u)
def pi_ext(ql,qh,tl,th,bl,bh):
 Ftl=law(tl)[2];Fth=law(th)[2];Fbl=law(bl)[2];Fbh=law(bh)[2]
 val=capital+Icost(tl,th)+ab*B(bl,bh)*B((Ftl-Fbh).l,(Fth-Fbl).u)-cost*B(ql,qh)
 return val*scale
def pi_cash(ql,qh):
 return B(ql,qh)*(B(law(qh)[0].l,law(ql)[0].u)-cost)*scale
up_cash=pi_cash(cl,ch).u
up_ext=pi_ext(ql,qh,tl,th,bl,bh).u
upper=np.where(ext,np.maximum(up_cash,up_ext),up_cash)
# Submit a rational pair of quotes. Preserve even discounts below one unit in last place.
trade=S(q)/S(t);dis=gammainc(m,b)+a*b*f(b)
quotes=[(F(float(old))*(1-F(float(e))),F(float(old)))for old,e in zip(trade,dis)]
assert all(F(r['c'])<=u<=v<=1 for r,(u,v)in zip(rows,quotes))
def require(flag,mask,label):
 bad=(~flag)&mask
 if bad.any():print('failed',label,bad.sum(),np.flatnonzero(bad)[:12],flush=True)
 assert not bad.any()
# Validated bank discount bracket; phi is strictly decreasing through it.
def bracket(eps):
 dt=exact(dis)
 wt=exact(trade)
 bl=np.maximum(0,lo(b-eps));bh=hi(b+eps);xl=lo(q-eps);xh=hi(q+eps)
 def discount(y):
  _,fy,Fy,_=law(y)
  return Fy+ab*B(y)*fy
 require(discount(bl).u<dt.l,ext,'discount left')
 require(discount(bh).l>dt.u,ext,'discount right')
 L=cstat(bl)[0];H=cstat(bh)[0]
 require((wt*B(xl)-H).l>bh,ext,'positive trade')
 def excess(y):
  lo_t=np.maximum(0,(wt*B(y)-H).l);hi_t=np.maximum(0,(wt*B(y)-L).u)
  return law(y)[0]-wt*B(law(hi_t)[0].l,law(lo_t)[0].u)
 require(excess(xl).l>0,ext,'mixed left')
 require(excess(xh).u<0,ext,'mixed right')
 tl=np.maximum(0,(wt*B(xl)-H).l);th=np.maximum(0,(wt*B(xh)-L).u)
 require(law(xl)[0].l>wt.u,~ext,'cash left')
 require(law(xh)[0].u<wt.l,~ext,'cash right')
 require((wt*B(xh)).u<capital.l,~ext,'cash balance')
 feasible=np.where(ext,pi_ext(xl,xh,tl,th,bl,bh).l,pi_cash(xl,xh).l)
 return feasible
feasible=bracket(5.e-11)
gap=hi(upper-feasible)
print('gap',np.min(gap),np.max(gap),np.max(gap/feasible),np.min(feasible),flush=True)
assert min(gap)>0 and max(gap)<1.e-7
answers=[]
for i,((u,v),r) in enumerate(zip(quotes,rows)):
 ans=checker.response(r,o['K'][i],a,a,str(u),str(v))
 assert ans[0]==('mixed' if ext[i] else 'cash')
 assert feasible[i]-1.e-10<=ans[-1]<=upper[i]+1.e-10,(i,feasible[i],ans[-1],upper[i])
 answers.append([str(u),str(v)]+ans)

print(json.dumps([dict(id=r['id'],decision=z[:2],lower=float(feasible[i]),upper=float(upper[i]))for i,(z,r)in enumerate(zip(answers,rd(INPUT)['members']))]))
