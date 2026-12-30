from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'iowa_spirits_competition'
ANSWER=PROJECT/'solutions'/'real'/'iowa_spirits_competition'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0475'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

from collections import defaultdict,Counter
x=rd(INPUT);shops=rd(DATA/'retailers.json')
products=x['product_order'];vendors=x['manufacturers'];retail=defaultdict(lambda:defaultdict(list))
for o,g,*qs in shops:
 for q,k in zip(qs,products):retail[k][g].append(q)
assert len(shops)==1365 and len(products)==4 and len(vendors)==4 and all(len(retail[k])==99 for k in products)
def short(v):return F(round(v*10**7),10**7)

def saleslaw(q,beta,formula):
 # q_j is the archived bottle count, u_j is the exact response coefficient to (2-v/b)^+.
 Q=sum(q)
 if formula=='peer':
  t=[F(v)/(1-beta*v/Q) for v in q]
  c=1+beta*sum(t)/Q
  u=[v/c for v in t]; E=sum(u)
  assert all(u0/v+beta*(E-u0)/Q==1 for u0,v in zip(u,q))
  assert (E<Q if len(q)>1 and beta>0 else E==Q)
 else:
  u=q;E=F(Q);assert all((1-beta)*F(u0,v)+beta*E/Q==1 for u0,v in zip(u,q))
 assert min(u)>0 and 0<=beta<1
 return E,u

def solve(m,formula,match=None):
 eta=F(m['eta']);beta=F(m['county_competition_share']);weights=list(map(F,m['shock_probabilities']));shock=list(map(F,m['shock']))
 assert min(shock)>0 and sum(weights)==1 and min(weights)>0 and sum(a*b for a,b in zip(shock,weights))==1 and (1-eta)**2==F(m['risk_aversion'])**2*sum(w*(v-1)**2 for w,v in zip(weights,shock))
 assert 0<eta<1
 answer={};stats={};values={v:F(0)for v in vendors}
 for k in products:
  base={};b={};cost={v:m['supplier_cost_cents'][v][k]for v in vendors}
  for g,q in retail[k].items():
   b[g]=eta*m['county_reference_cents'][g][k];base[g],u=saleslaw(q,beta,formula)
  cuts=sorted({2*r for r in b.values()},reverse=True)+[F(0)]
  assert min(cost.values())<cuts[0] and min(cost.values())>0
  zones=[];I=K=F(0)
  for hi,lo in zip(cuts,cuts[1:]):
   add=sum(base[g] for g in base if 2*b[g]==hi); I+=2*add;K+=2*add/hi
   zones.append((lo,hi,I,K))
  candidates=deviations=0;survivors=[];checked=0
  for lo,hi,I,K in zones:
   order=sorted(cost,key=cost.get)
   for r in range(1,len(order)+1):
    active=order[:r];checked+=1
    # Skip obviously impossible cost/price zones, retaining all boundaries.
    if cost[active[-1]]>=hi or (r<len(order) and cost[order[r]]<lo):continue
    v=(I/K+sum(cost[j]for j in active))/(r+1)
    if not lo<v<hi or set(active)!={h for h in cost if cost[h]<v}:continue
    candidates+=1
    Y={h:K*max(F(0),v-c)for h,c in cost.items()}
    S=sum(Y.values());assert S==I-K*v
    gains={}
    for h,y in Y.items():
     rivals=S-y; best=F(0)
     for vl,vh,A,B in zones:
      floor=max(vl,F(cost[h]))
      if floor>=vh or A-B*floor<=rivals:continue
      top=min(vh,(A-rivals)/B)
      opt=max(floor,min(top,((A-rivals)/B+cost[h])/2))
      profit=(opt-cost[h])*(A-B*opt-rivals)
      deviations+=1;best=max(best,profit)
     gains[h]=best-y*(v-cost[h]);assert gains[h]>=0
    if max(gains.values())==0:survivors.append((v,Y,S))
  print(formula,float(beta),k,candidates,len(survivors),deviations,flush=True)
  assert len(survivors)==1
  v,Y,S=survivors[0]
  if match is not None:
   h=match[k]
   assert v==F(h['price_cents']) and S==F(h['total_bottles']) and Y=={j:F(q)for j,q in h['manufacturer_bottles'].items()}
   assert {g:max(0,2-v/b[g]) for g in b}=={g:F(z) for g,z in h['county_order_multiplier'].items()}
  for h in cost:values[h]+=Y[h]*(v-cost[h])/100
  answer[k]=dict(price_cents=v,manufacturer_bottles=Y,total_bottles=S)
  stats[k]=dict(price_cents=float(v),bottles=float(S),participating_firms=sum(y>0 for y in Y.values()),positive_retailers=sum(len(q) for g,q in retail[k].items() if v<2*b[g]),active_county_markets=sum(v<2*b[g] for g in b),segments=len(zones),segments_times_prefixes=checked,stationary_points=candidates,surviving_equilibria=len(survivors),profitable_range_subintervals_checked=deviations,best_unilateral_gain=0)
 return answer,dict(products=stats,firm_USD={j:float(p) for j,p in values.items()},retail_complementarity_equations=5460,market_clearing_equations=4,manufacturer_components=16,scalar_gap=None)

print(json.dumps(solve(x,'peer'),default=float))
