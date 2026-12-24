"""Lower bounds valid even when a route delivers to several factories between hub visits."""
from pathlib import Path as P
from fractions import Fraction as F
import json,os,sys,hashlib,collections
from collections import defaultdict

def audit(d,sol):
 fleet={v['id']:v for v in d['vehicles']};lots={o['id']:o for o in d['orders']}
 par={o['id']:o for o in d['parent_orders']};a=sol['assignments']
 assert set(sol['routes'])==set(fleet) and set(a)==set(lots)
 picked=set();completed={};ports=defaultdict(list);total=0;events=visits=0
 for k,route in sol['routes'].items():
  stack=[];load=0;v=fleet[k];site=v['location'];now=v['available_seconds']
  for j,r in enumerate(route):
   f=r['location'];port=r['dock'];t=r['arrival_seconds'];s=r['start_seconds'];e=r['end_seconds']
   assert all(type(y)==int for y in (port,t,s,e)) and 1<=port<=d['dock_capacity'][f]
   assert s>=t>=now+d['travel_seconds'][site][f]
   ports[f,port].append((s,e));total+=d['distance'][site][f]
   visit=d['gate_seconds'];visits+=1
   for event in r['events']:
    events+=1;oid=event['order_id'];x=lots[oid];p=x['parent_id'];z=a[oid]
    assert p==z['parent_id']and k==z['vehicle_id'] and par[p]['quantity']==x['quantity']
    if event['type']=='pickup':
     h=z['dispatch_period']
     assert type(h)==int and s>=h*d['decision_seconds']>=x['release_seconds']
     assert oid not in picked and f==x['pickup']==par[p]['pickup'] and z['pickup_visit_index']==j and z['pickup_seconds']==s
     stack.append(oid);picked.add(oid);load+=x['quantity'];visit+=x['load_seconds']
    else:
     assert event['type']=='delivery'and stack.pop()==oid and f==x['delivery']==par[p]['delivery']
     assert z['delivery_visit_index']==j and z['completion_seconds']==e and p not in completed
     load-=x['quantity'];visit+=x['unload_seconds'];completed[p]=e
    assert 0<=load<=v['capacity']
   assert e==s+visit
   site=f;now=e
  assert not stack and not load
 assert picked==set(lots)and set(completed)==set(par)and completed==sol['parent_completion_seconds']
 for L in ports.values():
  L.sort();assert all(x[1]<=y[0]for x,y in zip(L,L[1:]))
 late=sum(max(0,completed[p]-par[p]['deadline_seconds']) for p in par)
 cost=F(total,len(fleet))+F(late*d['lambda'],3600)
 assert abs(float(cost)-sol['objective_value'])<1.e-8
 return dict(visits=visits,events=events,distance=total,late_seconds=late,checked=str(cost))
def links(o,d):
 from itertools import combinations
 g=d['gate_seconds'];dist=d['distance'];tm=d['travel_seconds']
 def times(x):return x['load_seconds']+x['unload_seconds']
 def slack(x):return x['deadline_seconds']-x['release_seconds']-2*g-tm['h'][x['delivery']]-times(x)
 for i,j in combinations(range(len(o)),2):
  x,y=o[i],o[j]
  if x['delivery']==y['delivery']:
   if slack(x)>=times(y) and slack(y)>=times(x):yield i,j,5
  else:
   a,b=(x,y)if x['delivery']=='w'else(y,x)
   if slack(a)>=b['load_seconds'] and slack(b)>=times(a)+g+tm['w']['e']:yield i,j,3
def savings(lots,d):
 # Integer Hungarian dual on two copies, giving a half-integral vertex cover.
 N=len(lots);A=[[0]*(N+1)for _ in range(N+1)]
 for i,j,value in links(lots,d):A[i+1][j+1]=A[j+1][i+1]=-value
 u=[0]*(N+1);v=u.copy();p=u.copy();prev=u.copy()
 for k in range(1,N+1):
  p[0]=k;j=0;slack=[100000]*(N+1);seen=[False]*(N+1)
  while True:
   seen[j]=True;i=p[j];delta=100000;l=0
   for t in range(1,N+1):
    if not seen[t]:
     reduced=A[i][t]-u[i]-v[t]
     if reduced<slack[t]:slack[t]=reduced;prev[t]=j
     if slack[t]<delta:delta=slack[t];l=t
   for t in range(N+1):
    if seen[t]:u[p[t]]+=delta;v[t]-=delta
    else:slack[t]-=delta
   j=l
   if not p[j]:break
  while j:p[j]=p[prev[j]];j=prev[j]
 w=[-u[i]-v[i]for i in range(1,N+1)]
 assert min(w)>=0 and all(w[i]+w[j]>=2*value for i,j,value in links(lots,d))
 return sum(w)//2

def lower(n,d):
 # Close each truck by an artificial return to the sole pickup hub, then
 # deduct a worst-case last return per truck. Partition by departures
 # from the hub. Credit a lot to its last hub departure before delivery:
 # all lots credited to the same segment were on board simultaneously.
 T=d['travel_seconds'];D=d['distance'];V=d['vehicles'];K=len(V);o=d['orders'];g=d['gate_seconds']
 hub,={t['pickup'] for t in o};ss=set(D);S=ss-{hub}
 assert len(S)==2 and all(t['delivery']in S and t['quantity']>0 for t in o)
 assert all(v['location']==hub and v['capacity']==d['vehicle_capacity']for v in V)
 assert len(o)==len({t['parent_id']for t in o})==len(d['parent_orders']) and d['lambda']==100
 p={x['id']:x for x in d['parent_orders']}
 assert all(p[t['parent_id']]['deadline_seconds']==t['deadline_seconds']for t in o)
 assert all(isinstance(t[k],int)and t[k]>=0 for t in o for k in ('load_seconds','unload_seconds','release_seconds','deadline_seconds'))
 for a in (T,D):
  assert all(a[x][y]<=a[x][z]+a[z][y] and a[x][y]>=0 for x in ss for y in ss for z in ss)
 closed={q:D[hub][q]+D[q][hub]for q in S}
 last=max(D[q][hub]for q in S)
 waves=defaultdict(list)
 for x in o:waves[x['release_seconds']].append(x)
 if n=='P0278-small':
  # If every order in a wave is delivered within the wave, charge
  # either the two separate tours or the shortest joint tour if it fits.
  # Otherwise a single late order pays the entire omitted wave charge.
  assert K==2 and d['vehicle_capacity']==6
  nominal=sum(closed.values());joint=min(D[hub][x]+D[x][y]+D[y][hub]for x in S for y in S if x!=y)
  val=0;R=sorted(waves)
  for i,r in enumerate(R):
   L=waves[r];assert {x['delivery']for x in L}==S
   if i+1<len(R):
    assert F(R[i+1]-max(x['deadline_seconds']for x in L),36)>=F(nominal,K)
   val+=nominal if sum(x['quantity']for x in L)>6 else min(nominal,joint)
  return F(val,K)-last,dict(epochs=len(R),tours=val,terminal_allowance=last)
 assert K==320 and hub=='h'and S=={'w','e'}and min(t['quantity']for t in o)*3>d['vehicle_capacity']
 # Even with a private truck, both gates, loading, travel and unloading
 # precede completion. Distinct parents allow summing unavoidable delays.
 lateness=sum(max(0,x['release_seconds']+2*g+x['load_seconds']+x['unload_seconds']+T[hub][x['delivery']]-x['deadline_seconds'])for x in o)
 if n=='P0278-large':
  # A closed tour visiting q costs at least closed[q]. At most two
  # lots are aboard, hence the sum of their half costs is valid.
  drive=F(sum(closed[x['delivery']]for x in o),2*K)-last
 elif n=='P0278-medium':
  # A paired tour can only save cost if neither lot gets even one
  # extra unavoidable second of tardiness (1/36 > 5/320). Mixed
  # destinations save 3 via w,e or zero via e,w. Different release
  # waves incur at least one second on the prior lot. In one wave,
  # both load times are necessary; separating two unloads at the same
  # site costs an extra gate >= the other unload. Thus links contains
  # every potentially useful pair. Bound total savings by vertex cover.
  assert closed=={'w':5,'e':5}and last==2 and D['h']['w']==D['h']['e']==3
  assert D['w']['e']==2 and D['e']['w']==5 and g>=max(x['unload_seconds']for x in o)
  assert all(t%600==0 for t in waves)and max(x['deadline_seconds']-x['release_seconds']for x in o)<600
  assert min(x['load_seconds']for x in o)>0 and T['h']['w']==T['h']['e']==102
  drive=F(5*len(o)-sum(savings(L,d)for L in waves.values()),K)-last
 else:raise ValueError(n)
 return drive+F(lateness,36),dict(unavoidable_late_seconds=lateness,net_distance_charge=str(drive))
def calc(n,source):
 raw=P(source).read_bytes();d=json.loads(raw)['model_data']
 low,parts=lower(n,d)
 report=dict(case_key=n,inputs=[hashlib.sha256(raw).hexdigest(),None],instance_sha256=hashlib.sha256(raw).hexdigest(),lower_bound=str(low),terms=parts,method='last-hub departure capacity cuts, release and service delay penalties, pair-saving dual')
 if n=='P0278-medium':
  arch=P(__file__).parent/'medium278-historical.json'
  if not arch.is_file():arch=P(__file__).parent/'historic278.json'
  b=arch.read_bytes()
  assert hashlib.sha256(b).hexdigest()=='6f0b3e2224eeee75c2da37585511d1520831cbef76db2033885257fc136ae050'
  decision=json.loads(b)
  assert decision['instance_sha256']=='5c2eae2203a53bb69f121a8b1f785c207bffff6f91df58e1c0a39aa8650ce45d'
  if os.getenv('OR_ROOT'):assert report['instance_sha256']==decision['instance_sha256']
  result=audit(d,decision['decisions']);v=F(result['checked']);assert v>=low
  report.update(visit_replay=result,visit_gap_percent=float(100*(v-low)/low))
 return report
if __name__=='__main__':
 n,source,target,sec=sys.argv[1:]
 r=calc(n,source)
 if os.getenv('OR_ROOT'):assert r['inputs']==json.loads((P(os.environ['OR_ROOT'])/'jobs.json').read_bytes())[n]['sha']
 P(target).write_text(json.dumps(r));print(r)

