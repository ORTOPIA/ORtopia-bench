"""Wave schedule and analytic certificate for the multi-visit model.
The direct-block-only adapter is stricter. Only the common lower bound
is submitted to the running queue. Keep the visit solution separately.
"""
from pathlib import Path as P
import collections,sys,json,hashlib
from fractions import Fraction as F
from last278 import lower,audit

def certify(d):
 a,parts=lower('P0278-small',d)
 assert a==159 and parts['tours']==332
 assert d['dock_capacity']==dict(hub=1,east=1,west=1)
 assert d['gate_seconds']==174 and d['decision_seconds']==600 and d['lambda']==100
 assert d['travel_seconds']=={'hub':{'hub':0,'east':68,'west':102},'east':{'hub':238,'east':0,'west':170},'west':{'hub':136,'east':102,'west':0}}
 assert all(d['distance'][i][j]*34==v for i,row in d['travel_seconds'].items()for j,v in row.items())
 waves=collections.defaultdict(list)
 for x in d['orders']:waves[x['release_seconds']].append(x)
 assert sorted(waves)==list(range(0,52800,2400))
 assert all(len(L)==4 and sum(x['delivery']=='east'for x in L)==2 for L in waves.values())
 # A late wave here means some order is still undelivered at the
 # following release. Its delay alone pays even the maximal closed trip
 # charge per fleet, the first-wave penalty and the missing return.
 for r,L in waves.items():
  assert F(r+2400-max(x['deadline_seconds']for x in L),36)>F(16,2)+F(45,36)+F(3,2)
 # Otherwise all waves' credited segments are distinct, as each
 # last hub departure supporting a delivery lies inside that wave.
 # Less than 45 total late seconds would force both east lots into
 # the first hub visit: the earliest possible completion via a later
 # visit is after both deadlines+45. This fills the vehicle completely.
 E=[x for x in waves[0]if x['delivery']=='east'];W=[x for x in waves[0]if x['delivery']=='west']
 assert sum(x['quantity']for x in E)==6 and 3*174+68>max(x['deadline_seconds']for x in E)+45
 first=174+sum(x['load_seconds']for x in E)
 # A third pickup or separate unloading visits would force a west
 # completion after both west deadlines+45. In the one-visit case:
 assert first+3*174+102>max(x['deadline_seconds']for x in W)+45
 early=first+2*174+102+sum(x['load_seconds']+x['unload_seconds']for x in W)
 assert early-min(x['deadline_seconds']for x in W)==45
 # The virtual terminal returns cost <=11 unless both trucks end east.
 # If last wave uses >=2 credited segments they cost >=16 instead of
 # 11, paying more than the missing 3. For just one credited segment,
 # both trucks ending east forces west before final east in this segment.
 # Its last east completion includes every last-wave service, 3 gates
 # and at least the hub-west-east travel. Delay then exceeds 54 s.
 L=waves[50400];assert sum(x['quantity']for x in L)<=6
 assert 3*174+102+102+sum(x['load_seconds']+x['unload_seconds']for x in L)>max(x['deadline_seconds']-50400 for x in L if x['delivery']=='east')+54
 return a+F(45,36)+F(3,2),waves

def schedule(d,waves):
 routes={v['id']:[]for v in d['vehicles']};cars=list(routes)
 ass={};com={}
 for r in sorted(waves):
  E,W=([x for x in waves[r]if x['delivery']==dest]for dest in ('east','west'))
  # All decisions depend only on the two lots per side just released.
  mix=sum(x['quantity']for x in E+W)<=6
  # The first truck always has an east drop; alternating the last
  # combined tour's truck leaves a second east terminal available.
  tasks=[(cars[1],W+E,[E,W])] if mix else [(cars[0],E,[E]),(cars[1],W,[W])]
  port=r
  for truck,lots,stops in tasks:
   row=routes[truck];loc=row[-1]['location']if row else 'hub'
   arr=(row[-1]['end_seconds']if row else 0)+d['travel_seconds'][loc]['hub']
   t=max(port,arr);end=t+174+sum(o['load_seconds']for o in lots);port=end
   for x in lots:ass[x['id']]=dict(parent_id=x['parent_id'],vehicle_id=truck,dispatch_period=r//600,pickup_visit_index=len(row),pickup_seconds=t)
   row.append(dict(location='hub',arrival_seconds=arr,start_seconds=t,end_seconds=end,dock=1,events=[dict(type='pickup',order_id=x['id'])for x in lots]))
   loc='hub'
   for drop in stops:
    q=drop[0]['delivery'];start=end+d['travel_seconds'][loc][q];end=start+174+sum(x['unload_seconds']for x in drop)
    for x in drop:
     ass[x['id']].update(delivery_visit_index=len(row),completion_seconds=end)
     com[x['parent_id']]=end
    row.append(dict(location=q,arrival_seconds=start,start_seconds=start,end_seconds=end,dock=1,events=[dict(type='delivery',order_id=x['id'])for x in reversed(drop)]))
    loc=q
 late=sum(max(0,com[o['id']]-o['deadline_seconds'])for o in d['parent_orders'])
 miles=sum(d['distance'][prev][e['location']]for row in routes.values()for prev,e in zip(['hub']+[s['location']for s in row],row))
 return dict(routes=routes,assignments=ass,parent_completion_seconds=com,objective_value=miles/2+late/36)

def run(name,source,dest):
 assert name=='P0278-small'
 raw=P(source).read_bytes();sha=hashlib.sha256(raw).hexdigest()
 assert sha=='9c1154d8c64a707d5e78389c52842377d55aff59c7d83c8925ad3b932dba802c'
 d=json.loads(raw)['model_data'];lo,waves=certify(d);s=schedule(d,waves);proof=audit(d,s)
 assert F(proof['checked'])==lo
 P(dest).with_name('visits-small.json').write_text(json.dumps(dict(problem_id='P0278',instance_sha256=sha,decisions=s)))
 record=dict(case_key=name,inputs=[sha,None],instance_sha256=sha,lower_bound=str(lo),original_visit_audit=proof,method='wave capacity cuts, first gate forcing and terminal return argument')
 print(record);P(dest).write_text(json.dumps(record))
if __name__=='__main__':run(*sys.argv[1:4])

