"""P0123 medium and large. All passengers go to the terminal. Use the
first boarding stations on ordinary trains. On the large instance move
the final cohort's station 8 group onto a train stopping at 8 only.
Compute capacity, stock and passenger decisions for every scenario anew.
"""
from fractions import Fraction as F
import os,json,sys,hashlib,collections
from pathlib import Path as P
def create(d):
 M=len(d['dwells']);S=d['stations'];assert M in (3,120) and S==22
 U=8 if M==120 else 3
 tt=[]
 for i in range(M):
  stops=set(range(1,U+1))
  if M==120 and i==M-2:stops.remove(8)
  if i==M-1:stops={8} if M==120 else set()
  arr=[];dep=[];now=d['baseline_arrivals'][i]+(3 if i<M-1 else 0)
  for u in range(S):
   arr.append(now)
   if u in {0,S-1} or u in stops:now+=d['dwells'][i]
   dep.append(now);now+=d['running_time']
  tt.append(dict(id=d['train_order_ids'][i],arrival=arr,departure=dep))
 by={u:[(t['departure'][u],i)for i,t in enumerate(tt)if t['departure'][u]>t['arrival'][u]]for u in range(1,U+1)}
 scs=[];total=F(0);costs=[]
 from bisect import bisect_left
 for s in d['scenarios']:
  forms=[[1]*S for _ in tt];loads=[[0]*(S-1)for _ in tt];paths=[]
  pa=0
  for p in s['passengers']:
   u=p['origin'];n=p['size'];at=p['arrival'];assert p['destination']==21
   tm,i=by[u][bisect_left(by[u],(at,-1))]
   ride=tt[i]['arrival'][21]-tm
   for k in range(u,21):loads[i][k]+=n
   paths.append(dict(passenger=p['id'],mode='FLS',service=i,wait=tm-at,ride=ride))
   pa+=n*(2*(tm-at)+ride)
  free=d['initial_units'].copy()
  for u in range(1,U+1):
   for i,line in enumerate(loads):
    while 20*forms[i][u]<line[u]:
     v=u
     while v and free[v]==0:v-=1
     if v:free[v]-=1
     for t in range(v,21):forms[i][t]+=1
  inv=[]
  for u in range(1,21):
   E=collections.Counter()
   for t,f in zip(tt,forms):
    E[t['arrival'][u]]+=f[u-1];E[t['departure'][u]]-=f[u]
   q=d['initial_units'][u];tr=[]
   for a,dif in sorted(E.items()):
    q+=dif;assert 0<=q<=d['depot_capacity'][u];tr.append([a,q])
   inv.append(dict(station=u,events=tr))
  op=sum(22+14*v for row in forms for v in row[:-1])
  val=F(pa+op,8)
  scs.append(dict(scenario=s['id'],objective=float(val),operator_cost=op/8,passenger_cost=pa/4,drt=[],formations=forms,assignments=paths,inventory=inv,loads=loads))
  costs.append(pa+op);total+=F(str(s['probability']))*val
 return dict(timetable=tt,objective=float(total),scenario_solutions=scs),total,costs

def main():
 n,fi,fo,sec=sys.argv[1:]
 assert n in ['P0123-large','P0123-medium']and __debug__
 root=P(os.environ['OR_ROOT']);job=json.loads((root/'jobs.json').read_bytes())[n]
 raw=P(fi).read_bytes()
 assert job['sha']==[hashlib.sha256(raw).hexdigest(),None]
 sys.path.insert(0,str(root/'repo'/job['prefix']/'solver_code'))
 import model_constraints
 data=json.loads(raw);d=data['completed_model']
 assert [F(str(x['probability']))for x in d['scenarios']]==[x['probability']for x in json.loads(raw,parse_float=F)['completed_model']['scenarios']]
 cand,value,costs=create(d)
 if n.endswith('large'):
  from dual123_150 import prove
  proof=prove(data);lb=F(proof['exact'])
 else:
  from mid123_150 import verify
  proof=verify(d);lb=F(proof['value'])
 assert value==lb,(value,lb)
 check=model_constraints.check_solution(data,cand)
 assert check['passed']and abs(check['objective_recomputed']-float(value))<1.e-7
 out=P(fo);file=out.parent/'candidate.json'
 file.write_text(json.dumps(cand,separators=(',',':'),allow_nan=False))
 (out.parent/'proof150.json').write_text(json.dumps(dict(proof=proof,scenario_eighths=costs,match=str(value))))
 v=dict(case_key=n,instance_sha256=job['sha'][0],lower_bound=str(value),upper_bound=str(value),exact_equality=True,validation=check,method='Optional stops with scenario-specific stock prices, exact probability arithmetic, timetable and passenger replay')
 out.write_text(json.dumps(v,allow_nan=False));print(n,str(value),float(value),check['checked'],flush=True)
if __name__=='__main__': main()
