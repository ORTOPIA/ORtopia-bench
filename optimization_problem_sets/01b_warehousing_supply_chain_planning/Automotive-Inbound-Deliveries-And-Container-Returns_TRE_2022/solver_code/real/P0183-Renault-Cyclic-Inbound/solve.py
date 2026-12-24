import json,sys,time,os,hashlib,collections,math,itertools,csv,io,zipfile,urllib.request,statistics
from pathlib import Path
from fractions import Fraction as F
r=Path.home()/'optimization_runs'
def get(k):return json.loads(Path(k+'.json').read_bytes())
def h(p):
 with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def save(k,obj):
 t=Path(k+'.partial');t.write_text(json.dumps(obj,indent=2,ensure_ascii=False)+'\n');t.replace(k+'.json')

import random
x=get('input');V=F(x['vehicle_volume']);W=x['vehicle_mass'];vs=x['vendors'];Q=F(1,4)
def local(v):
 d,m,e,r=(F(v[k]) for k in ('volume','mass','empty_volume','empty_mass'))
 y=max(d/V,m/W);z=max(e/V,r/W)
 fee=x['arrival_fee'];I=v['inventory']
 def inv(t):return 2*t+I*(F(4,t)-1)/2
 p={}
 def test(mode,q,c):
  n=len(q);o=min((i for i in x['events'] if i<=sum(t>=Q for t in q)),key=inv)
  val=c+inv(o)+fee*n
  k=(mode,n)
  opt=(val,tuple(sorted(q)),o)
  if k not in p or opt<p[k]:p[k]=opt
 M=max(Q,F(x['ltl_min'],1)/m)
 def ltl(t):
  return t*min(F(b) for lo,a,b in zip(x['ltl_borders'],x['ltl_borders'][1:],v['ltl_rates']) if lo<=t<=a)
 for n in x['events']:
  if n*M>1:continue
  cand={(F(1,n),)*n}
  if n==2:
   for a in [M]+[u/t for t in (m,r) for u in x['ltl_borders'][1:-1]]:
    if M<=a<=1-M:cand.add((a,1-a))
  for q in cand:test('L',q,sum(ltl(u*m)+ltl(u*r) for u in q))
 low=F(x['min_volume'])/d
 if low<=1:
  for md in ('D','C'):
   if md=='C':its=[(F(a)/m,b) for a,b in zip(x['ces_borders'][2:],x['ces_fees'][1:])]
   else:
    ends=sorted({F(1)}|{u/t for t in (y,z) for u in range(1,math.ceil(t))})
    its=[(a,x['ftl_price']*(math.ceil(a*y)+math.ceil(a*z))) for a in ends]
   its=[(min(a,F(1)),b) for a,b in its if a>=low]
   if not its:continue
   for n in x['events']:
    if n*low>1 or n*its[-1][0]<1:continue
    for g in itertools.combinations_with_replacement(its,n):
     if sum(a for a,b in g)<1:continue
     for t in x['events']:
      if t>n:continue
      base=[max(low,Q if j>=n-t else 0) for j in range(n)]
      if sum(base)>1 or any(u>a for u,(a,b) in zip(base,g)):continue
      space=1-sum(base);tot=sum(a for a,b in g)-sum(base)
      vec=[u+(a-u)*space/tot if tot else u for u,(a,b) in zip(base,g)]
      if md=='C':val=sum(min(b for a,b in its if a>=u) for u in vec)
      else:val=x['ftl_price']*sum(math.ceil(u*y)+math.ceil(u*z) for u in vec)
      test(md,vec,val)
 return p
opts=[local(v) for v in vs]
def budget(limit):
 dp={0:(F(0),())}
 for tab in opts:
  nd={}
  for k,(c,seq) in dp.items():
   for key,(a,vec,o) in tab.items():
    md,n=key;u=k+(n if md=='C' else 0)
    if u>limit:continue
    e=(c+a,seq+(key,))
    if u not in nd or e<nd[u]:nd[u]=e
  dp=nd
 return min(dp.values())
lower,choice=budget(x['express']*4);nocap=[min(p,key=lambda t:p[t][0]) for p in opts]
plain=sum(p[k][0] for p,k in zip(opts,nocap))
print('relaxations',float(plain),float(lower),collections.Counter(nocap),collections.Counter(choice),flush=True)
H=list(x['storage'])
def patterns(v,tab,key):
 md,n=key;c,t,o=tab[key]
 d,m,e,r=(F(v[k]) for k in ('volume','mass','empty_volume','empty_mass'))
 docks=[float(F(v['dock_volumes'].get(k,'0'))/F(x['storage'][k])) for k in H]
 for days in ({1:[(t,) for t in range(4)],2:[(0,2),(1,3)],4:[(0,1,2,3)]}[n]):
  for vals in sorted(set(itertools.permutations(t))):
   q=[F(0)]*4
   for j,a in zip(days,vals):q[j]=a
   if md=="L" and n>1 and sum(q[:2])>sum(q[2:]):continue
   sums=[a-(j+1)*Q for j,a in enumerate(itertools.accumulate(q))]
   s0=-min(sums);stock=[i+s0+F(x['safety']) for i in sums]
   loads=[]
   for u in q:
    if md=='D':loads.extend((math.ceil(max(d/V,m/W)*u),0,0,0))
    if md=='C':loads.extend((0,0,0,int(u>0)))
    if md=='L':loads.extend((0,float(u*d/V),float(u*m/W),0))
   loads.extend(float(u)*a for u in stock for a in docks)
   yield (dict(code=v['code'],mode=md,q=list(map(str,q)),freq=o,s0=str(s0),cost=str(c)),[(j,a) for j,a in enumerate(loads) if a])
P=[list(patterns(v,p,key)) for v,p,key in zip(vs,opts,choice)]
A=[0.]*(16+4*len(H))
def add(i,k,sgn):
 for j,a in P[i][k][1]:A[j]+=sgn*a
def score():
 f=0
 for i in range(0,16,4):
  f+=max(0,A[i]+max(A[i+1],A[i+2])-x['gate']+1e-6)**2+max(0,A[i+3]-x['express'])**2*5
 for v in A[16:]:
  if v>.999999:f+=100*(v-.999999)**2
 return f
def dump():
 save('solution',dict(lower=str(lower),no_courier_limit=str(plain),no_limit=[m+str(n) for m,n in nocap],choices=[P[i][k][0] for i,k in enumerate(sel)],weekly_relaxation_attained=True))
 print('done',A[:16],max(A[16:]),flush=True)
def main():
 random.seed(183);global sel
 print('weekly necessities', [sum(sum(a for j,a in p[0][1] if j<16 and j%4==k) for p in P) for k in range(4)],flush=True)
 for trial in range(5):
  A[:]=[0.]*len(A);sel=[random.randrange(len(p)) for p in P]
  for i,k in enumerate(sel):add(i,k,1)
  val=score()
  for a in range(150000):
   if val<1e-15:dump();return
   i=random.randrange(len(P));k=random.randrange(len(P[i]));b=sel[i]
   if k==b:continue
   add(i,k,1);add(i,b,-1);now=score()
   if now<val or random.random()<math.exp((val-now)/(7*.000001**(a/150000))):
    sel[i]=k;val=now
   else:add(i,b,1);add(i,k,-1)
  print('trial',trial,val,A[:16],max(A[16:]),flush=True)
 raise RuntimeError('weekly lower bound only, disaggregation pending')
main()
