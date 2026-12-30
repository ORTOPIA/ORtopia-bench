from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'I012'
ANSWER=PROJECT/'solutions'/'real'/'I012'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'optimal_solution.json'
PID='P0046'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

BASE=DATA
def pin(pid):
 need(pid==PID,'identifier')
 return dict(input_path=str(INPUT),input_sha=sha(INPUT),decision_path=str(RESULT))


from collections import Counter,defaultdict

import xml.etree.ElementTree as ET

pid='P0046'

source=HERE

cache=HERE

def keys(t,b,e):return (t['origin']+'/dep/'+str(b//60), t['dest']+'/arr/'+str(e//60))

def slots(d):
 obs=Counter();streams=set();L=d['legs'];T=d['F']
 for i in T:
  m=L[i];obs.update(keys(m,m['start'],m['end']))
  streams.update(q.rsplit('/',1)[0]for q in keys(m,m['start'],m['end']))
 first=min(L[i]['start']for i in T)//60;last=(max(L[i]['end']for i in T)+d['parameters']['max_delay'])//60
 z={}
 for key in sorted(streams):
  names=[key+'/'+str(h)for h in range(first,last+1)];u=max(obs[a]for a in names)
  for a in names:z[a]={'u':u,'scheduled':obs[a]}
 return z

def check(d,x):
 need(set(x)=={'routes','cancelled','all_other_route_variables'} and x['all_other_route_variables']==0,'Eq7')
 L=d['legs'];P=d['parameters'];fleet=d['tails'];F=set(d['F']);M=set(d['M']);cancel=x['cancelled']
 need(type(cancel)==list and len(set(cancel))==len(cancel) and all(type(i)==int and i in F for i in cancel),'Eq8 cancellation allowed only for flights')
 need(len(x['routes'])==len(fleet),'Eq5 one route or empty choice per tail')
 count=Counter();slot=Counter();delays=swaps=0;req=0
 for c,(a,path)in enumerate(zip(fleet,x['routes'])):
  need(type(path)==list,'Eq5 route')
  clock=a['start'];airport=a['origin'];last=None;local=Counter()
  for i,b,e in path:
   need(all(type(q)==int for q in (i,b,e))and 0<=i<len(L),'time and row')
   m=L[i];need(m['origin']==airport and b>=clock and e-b==m['end']-m['start'],'ordered times')
   if last is not None:need(i in d['successors'][last]and b>=clock+P['turn']*(i in F and last in F),'turn / compatibility')
   if i in M:need(c==m['tail'] and b==m['start'],'maintenance identity and fixed time')
   else:
    lag=b-m['start'];need(0<=lag<=P['max_delay'],'departure delay')
    slot.update(keys(m,b,e));delays+=lag;swaps+=int(c!=m['tail'])
   count[i]+=1;local[i]+=1;clock=e;airport=m['dest'];last=i
  need(not path or (clock<=a['end'] and airport==a['dest']),'aircraft endpoint')
  for i in d['R_c'][c]:need(local[i]==1,'Eq4 required maintenance');req+=1
 need(all(count[i]+int(i in cancel)==1 for i in F),'Eq2 flight partition')
 need(all(count[i]<=1 for i in M),'Eq3 maintenance capacity')
 limits=d['S'];need(all(k in limits and v<=limits[k]['u'] for k,v in slot.items()),'Eq6 directional slot overflow')
 need(req==len(M)==29 and sum(slot.values())==2*(len(F)-len(cancel)),'incidence')
 return dict(objective=P['weightCancelFlight']*len(cancel)+P['weightFlightDelay']*delays+P['weightFlightSwap']*swaps,flights=len(F),required_maintenance=req,aircraft=len(fleet),flight_cancellations=len(cancel),delay_minutes=delays,swaps=swaps,slot_rows=len(limits),saturated=sum(v==limits[k]['u']for k,v in slot.items()),used_slots=len(slot),movement_incidence=sum(slot.values()))

def price(d):
 # Drop the slot rows, retain all maintenance. Earliest departure for a fixed
 # leg sequence minimizes positive delay and weakly enlarges every future option.
 # Price all legal flights using integer duals. State (leg,end,maintenance done)
 # dominates any costlier state at the same leg and bit that arrives no earlier.
 lp=rd(source/'dual.json');scale=lp['scale'];p=lp['flight_prices'];L=d['legs'];P=d['parameters']
 need(all(p[i]<=scale*P['weightCancelFlight']for i in d['F'])and all(p[i]==0 for i in d['M']),'cancel cap')
 prev=[[]for _ in L]
 for j,ls in enumerate(d['successors']):
  for i in ls:prev[i].append(j)
 cost=[]
 for c,a in enumerate(d['tails']):
  need(len(d['R_c'][c])<=1,'bit domain');best=0 if not d['R_c'][c]else 10**18
  states=[[] for _ in L]
  for i,l in enumerate(L):
   m=l['maintenance'];dur=l['end']-l['start'];last=min(a['end']-dur,l['start']+(0 if m else P['max_delay']))
   if (m and c!=l['tail'])or last<max(a['start'],l['start']):continue
   cand={}
   if a['origin']==l['origin']:cand[False,max(a['start'],l['start'])]=0
   for j in prev[i]:
    turn=P['turn']*(not m and not L[j]['maintenance'])
    for done,end,v in states[j]:
     start=max(end+turn,l['start']);q=(done,start)
     if start<=last and v<cand.get(q,10**18):cand[q]=v
   low={}
   for (done,t),v in sorted(cand.items()):
    b=done or m;v+=0 if m else scale*((t-l['start'])*P['weightFlightDelay']+(c!=l['tail'])*P['weightFlightSwap'])-p[i]
    if v>=low.get(b,10**18):continue
    low[b]=v;states[i].append((b,t+dur,v))
    if l['dest']==a['dest']and (b or not d['R_c'][c]):best=min(best,v)
  need(best<10**18,'pricing feasibility');cost.append(best)
 ans=F(sum(cost)+sum(p),scale)
 need(ans==218 and sum(cost)+sum(p)==lp['bound_numerator'],'full pricing')
 return dict(lower_exact=ans,source=str(source/'dual.json'),sha256=sha(source/'dual.json'),min_by_tail=cost,scale=scale)
