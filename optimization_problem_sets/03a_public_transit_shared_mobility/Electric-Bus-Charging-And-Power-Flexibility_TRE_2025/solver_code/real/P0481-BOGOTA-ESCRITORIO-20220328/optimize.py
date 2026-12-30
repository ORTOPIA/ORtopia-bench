from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0481-BOGOTA-ESCRITORIO-20220328'
ANSWER=PROJECT/'solutions'/'real'/'P0481-BOGOTA-ESCRITORIO-20220328'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0481'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

"""Exact price-floor lower bound and a physical 162-socket realization for the registered positive-payment follower."""
import csv,hashlib,json,math,os,runpy,collections,copy
from fractions import Fraction as F
from pathlib import Path as P
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,d):P(n).write_text(json.dumps(d,sort_keys=True,ensure_ascii=False,indent=2,allow_nan=False)+'\n')
def fr(x):return F(str(x))
x=rd(INPUT);prices=list(map(fr,x['price_COP_per_kWh']));pub=rd(RESULT);d=pub['decisions'];chains=d['chains'];J=x['jobs']
def peak(factor):
 return max((sum(j['start']<=t<2*j['end']-j['start']+factor*j['buffer'] for j in J),t) for t in {k['start'] for k in J})
lb,when=peak(1)
witness=[k['id'] for k in J if k['start']<=when<k['ready']]
assert lb==len(chains)
save('overlap.json',dict(t=when,trips=witness))
T=x['slots'];m=x['shared_chargers']*2;assert m==162 and T==720
old=collections.Counter(int(k) for b in chains for k,v in b['charging_Wh'].items() if v>0)
def pack(factor):
 # One uninterrupted plug visit per bus, assign one of the two named sockets of a charger.
 free=[0]*m;p=collections.defaultdict(list);power=[0]*T
 for k,b in sorted(enumerate(chains),key=lambda kv:(kv[1]['depart_s'],-kv[1]['energy_Wh'],kv[0])):
  ready=max(0,math.ceil((b['return_s']-86400)/120))
  limit=min(150,b['depart_s']//120)
  e=math.ceil(factor*b['energy_Wh']);need=(e+2499)//2500
  u=min(range(m),key=lambda u:(max(ready,free[u]),free[u],u))
  first=max(ready,free[u]);last=first+need
  if last>limit:return None
  free[u]=last
  p[u].append(dict(chain=k,start=first,end_exclusive=last))
  if factor==1:b['charging_Wh']={}
  for t in range(first,last):
   v=min(e,2500);e-=v;power[t]+=v
   if factor==1:b['charging_Wh'][str(t)]=v
  assert e==0
 return dict(plan=p,peak_wh=max(power),latest_slot=max(free),used_sockets=len(p),power=power)
a=pack(1);assert a
power=a.pop('power');save('plug_plan.json',a)
assert sum(power)==sum(b['energy_Wh'] for b in chains) and max(power)<=405000
bg=list(map(fr,x['baseline_kW']))
c=fr(x['energy_price_compensation_COP_per_kWh']);u=fr(x['unserved_price_COP_per_kWh'])
assert u>=max(prices)
def dr(c,amp,total):
 # For every feasible response, payments cover c*sum C + u*sum(C-S) (follower may abstain).
 # Lagrange multiplier p for total C>=S, valid upper price p<=u.
 caps=[amp*v for v in bg];budget=total*sum(bg)
 def bound(p):
  return sum((min(F(),c+p-k)+min(F(),k-p))*v for k,v in zip(prices,caps))
 opt,p=max((bound(p),p) for p in prices+[v-c for v in prices] if p<=u)
 C=[F()]*24;S=[F()]*24
 high=sorted(range(24),key=lambda h:-prices[h]);low=sorted(range(24),key=lambda h:prices[h])
 i=j=0;rem=budget
 while i<len(high) and j<len(low) and rem>0 and prices[high[i]]-prices[low[j]]>c:
  h,l=high[i],low[j];qty=min(rem,caps[h]-C[h],caps[l]-S[l])
  rem-=qty;C[h]+=qty;S[l]+=qty
  if C[h]==caps[h]:i+=1
  if S[l]==caps[l]:j+=1
 assert sum(C)==sum(S)<=budget
 cost=sum(k*(s-r)+c*r for k,s,r in zip(prices,S,C))
 assert cost>=opt
 return C,S,cost,opt,p
C,S,cost,lower,p=dr(c,fr(x['curtailment_power_fraction']),fr(x['curtailment_energy_fraction']))
assert lower==cost
d['response']=dict(offer_COP_per_kWh=float(c),unserved_kWh=0,load_curtailment_kW_hourly=list(map(float,C)),shifted_load_kW_hourly=list(map(float,S)))
base=sum(v*k for v,k in zip(bg,prices));energy=sum(power)
pay=sum(prices[t//30]*e/1000 for t,e in enumerate(power))
assert pay==min(prices)*energy/1000
total=base+pay+lower
N=[];b=x['sbase_kVA'];R=x['r_ohm']*b/1000/x['kv']**2;X=x['x_ohm']*b/1000/x['kv']**2
for t in range(T):
 h=t//30;pload=(float(bg[h]+S[h]-C[h])+.03*power[t])/b;qload=.6*float(bg[h])/b
 w=1-2*(R*pload+X*qload)
 I=2*(pload**2+qload**2)/(w+math.sqrt(w*w-4*(R*R+X*X)*(pload**2+qload**2)))
 real=pload+R*I;imag=qload+X*I
 V=1-2*(R*real+X*imag)-(R*R+X*X)*I
 assert .81<=V<=1.21 and abs(I-real**2-imag**2)<1e-10
 N.append([pload,qload,real,imag,I,V])
d['network_p_q_P_Q_I_Vdown_pu_by_slot']=N
save('solution.json',pub)
