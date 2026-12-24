from fractions import Fraction as F
import itertools as it
from collections import Counter
import math

def solve(d):
 fl=d['flights'];mask={q:1<<i for i,q in enumerate(fl)};sc=d['scenarios'];aa=d['aircraft'];assert len(aa)==2 and len(fl)==6 and len(sc)==11
 assert len(set(s['probability']for s in sc.values()))==1
 costs={};P=F(1,11);phase={i:sum(d['advance_cancel_cost'][q]for q in fl if i&mask[q])for i in range(64)}
 for name,s in sc.items():
  cap=s['slot_capacity'];base='A';assert list(d['base_requirement'])==[base]
  def routes(ac,port,tm,m,c,slots):
   yield m,c,slots,int(port==base)
   for cp in s['flight_copies']:
    bit=mask[cp['flight']]
    if bit&m or cp['origin']!=port or cp['departure']<tm or ac not in cp['compatible_aircraft']or cp['arrival']>s['horizon']:continue
    use=slots+Counter(cp['slot_use'])
    if any(v>cap[z] for z,v in use.items()):continue
    yield from routes(ac,cp['destination'],cp['arrival']+aa[ac]['turnaround'],m|bit,c+cp['swap_cost'][ac]+cp['delay_cost'],use)
  allways=[list(routes(ac,r['airport'],r['ready_time'],0,0,Counter()))for ac,r in aa.items()]
  fixed={}
  for (m,a,u,b),(l,c,v,e)in it.product(*allways):
   if m&l or any(z>cap[j] for j,z in (u+v).items()):continue
   g=m|l
   w=a+c+d['base_penalty'][base]*max(0,d['base_requirement'][base]-b-e)
   fixed[g]=min(w,fixed.get(g,10**20))
  costs[name]={j:min(w+sum(s['cancel_cost'][q]for q in fl if not mask[q]&(z|j))for z,w in fixed.items() if not z&j)for j in phase}
 z,j=min((phase[j]+P*sum(costs[s][j]for s in sc),j)for j in phase)
 raw,j1=min((phase[j]+sum(sc[s]['probability']*costs[s][j]for s in sc),j)for j in phase)
 assert j==j1 and float(z)==float(raw)
 return raw,j
