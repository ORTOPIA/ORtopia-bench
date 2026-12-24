"""OD cut lower envelopes with turnback cardinality and timetable DP for P0158."""
import json,math,time
from pathlib import Path
from fractions import Fraction as F
import numpy as np

def store(p,x):
 Path(p).write_text(json.dumps(x,separators=(',',':'),allow_nan=False,default=lambda z:z.item()))
def envelope(d,x,kind):
 # Minimum permissible separation between service reference departure times
 # for a connection from the opposite direction into x.
 n=d['n'];origin=d['short_sections'][x][0] if kind else 0
 end=d['short_sections'][1-x][1] if kind else n-1
 return d['offsets'][1-x][end]-d['offsets'][x][origin]+d['dwell'][x][origin]+d['turn_min']
def cut_cost(requests,raw,x,short):
 # A selected set of track segments separates an OD iff one or more selected
 # segments lie between its two stops. Each passenger delivered so far must
 # have crossed at least one such segment. Count each passenger exactly once.
 # At a full-train departure count any undelivered separated passenger in
 # the eligible external or transfer queue. At a short departure use only
 # the direct OD submatrix that remains eligible on every departure.
 # DP adds the demand for a new rightmost cut c from origins strictly to the
 # right of the previous cut (i-1), then subtracts segment capacities.
 if not requests:return {}
 n=raw['n'];a,b=raw['short_sections'][x]
 lo,hi=(a,b)if short else (0,n-1)
 eps=10**6;cap=raw['capacity']
 scenarios=raw['scenarios'];weight=np.array([float(s['probability'])for s in scenarios])
 z=np.array([[[[int(eps*y)for y in line]for line in row]for row in sc['od_by_slot'][x]]for sc in scenarios],np.int64)
 assert z.min()>=0 and len(z.shape)==4 and z.shape[2:]==(n,n)
 edge=np.asarray(raw['slot_edges'],dtype=np.int64);offset=np.asarray(raw['offsets'][x],dtype=np.int64)
 assert edge.tolist()==raw['slot_edges'] and offset.tolist()==raw['offsets'][x]
 delta=np.diff(edge);L=int(delta[0]);assert np.all(delta==L) and L>0
 assert max(int(z.max())*L*(n*n)*len(delta)*2,cap*len(raw['departure_bounds'][x])*eps*L*n)<2**62
 points=sorted(requests);distinct=sorted({p[0]for p in points});mp={t:j for j,t in enumerate(distinct)}
 # Unit eps * L is common to every time slot. All cut arithmetic is integer.
 dur=np.clip(np.array(distinct)[:,None,None]+offset[None,:,None]-edge[None,None,:-1],0,L)
 units=np.einsum('tin,pnij->tpij',dur,z,optimize=False)
 below=[]
 for c in range(lo,hi):
  row=units[:,:,lo:c+1,c+1:hi+1].sum(axis=3)
  below.append(row[:,:,::-1].cumsum(axis=2)[:,:,::-1])
 result={};P=len(scenarios)
 for base in range(0,len(points),max(1,24576//P)):
  batch=points[base:base+max(1,24576//P)]
  ind=np.array([mp[t]for t,_,_ in batch]);jcap=np.array([j*cap*eps*L for t,j,f in batch])[:,None]
  fcap=np.array([f*cap*eps*L for t,j,f in batch])[:,None]
  dp=np.zeros((len(batch),P,hi-lo+1),dtype=np.int64)
  for u,add in enumerate(below):
   deduct=jcap if a<=lo+u<b else fcap
   dp[:,:,u+1]=(dp[:,:,:u+1]+add[ind]).max(axis=2)-deduct
  z2=(dp.max(axis=2)/(eps*L))@weight
  result.update(zip(batch,z2.tolist()))
 return result
def direction(d,raw,x,mandatory=None):
 # m arriving turnbacks in k jobs means >=m-(k-j) linked among the first j.
 # Their source trains are distinct with earliest starts separated by head_min.
 # The same counting argument works independently for each service type.
 n=d['n'];bounds=d['departure_bounds'][x];k=len(bounds);A,B=d['short_sections'][x]
 head=d['head_min'];span=d['head_max'];W=np.array(d['weights'])/sum(d['weights'])/d['normalizers']
 S=d['scenarios'];pr=np.array([s['probability']for s in S]);cap=d['capacity']
 assert 0<head<=span and min(W)>0 and min(pr)>0 and d['underload_weight']>=0
 assert k==len(d['departure_bounds'][1-x]) and min(envelope(d,x,b) for b in [0,1])>0
 pk=d['departure_bounds'][1-x][0][0]
 e0=envelope(d,x,False);e1=envelope(d,x,True);em=min(e0,e1)
 def thresh(m,e):return pk+(m-1)*head+e if m>0 else -np.inf
 base=np.maximum.accumulate(np.array([v[0]for v in bounds])-np.arange(k)*head)+np.arange(k)*head
 inside=set(range(A,B))
 # In any prefix, total covered flow across each cut cannot exceed the sum
 # of demands already present, even if each uses the best service available.
 # A short service necessarily has zero load outside its service interval.
 od=np.asarray([s['od_by_slot'][x]for s in S]);edges=np.asarray(d['slot_edges']);offset=np.asarray(d['offsets'][x])
 times=np.array([v[1]for v in bounds])[:,None]+offset[None,:]
 fractions=np.clip((times[:,:,None]-edges[:-1])/np.diff(edges),0,1)
 cumulative=np.einsum('jiz,pzid->pjid',fractions,od)
 thru=np.stack([cumulative[:,:,:c+1,c+1:].sum(axis=(2,3))for c in range(n-1)],axis=2)
 aim=cap*d['load_lb'];under=[]
 if mandatory is not None: extra=mandatory(d,x)
 for f in range(k+1):
  # Service opportunities through a cut in each departure prefix.
  prefix=np.arange(1,k+1)
  m=np.array([prefix if c in inside else np.maximum(0,prefix-(k-f))for c in range(n-1)]).T
  shortage=np.maximum(0,(m*aim-thru).max(axis=1))
  if mandatory is not None:
   shortage=np.maximum(shortage,m[-1]*aim-thru[:,-1]+extra[f])
  shortage=shortage.sum(axis=1)
  outside=(k-f)*(n-1-(B-A))*aim
  under.append((pr@(shortage+outside))/cap*d['underload_weight']*W[0])
 rows={};full=set();short=set()
 for m in range(max(0,k-d['fleet_limit']),k+1):
  if thresh(m,em)>bounds[-1][1]:continue
  for j in range(1,k+1):
   for f in range(j+1):
    t=max(base[j-1],thresh(m-(k-j),em),thresh(m,em)-(k-j)*span,thresh(m-(k-f),e0),thresh(m-(k-(j-f)),e1))
    if t>bounds[j-1][1]+1e-7:continue
    time_lo=math.floor(t)
    u=(time_lo,j,f);v=(time_lo,j,0)
    rows[m,j,f]=(u,v)
    if f>0:full.add(u)
    if f<j:short.add(v)
 fcost=cut_cost(full,raw,x,False);scost=cut_cost(short,raw,x,True)
 opt={}
 for m in sorted({m for m,j,f in rows}):
  dp={0:(0,[])}
  for j in range(1,k+1):
   nxt={}
   for f,(z,path) in dp.items():
    for typ in (0,1):
     t=f+1-typ
     if (m,j,t)not in rows:continue
     u,v=rows[m,j,t];value=z+W[1]*(scost[v] if typ else fcost[u])
     if t not in nxt or value<nxt[t][0]:nxt[t]=(value,path+[typ])
   dp=nxt
  for f,(z,path) in dp.items():opt[m,f]=(float(z+under[f]),path)
 return opt
def bound(d,raw,mandatory=None):
 k=len(d['departure_bounds'][0]);parts=[direction(d,raw,i,mandatory)for i in (0,1)]
 cost=d['weights'][2]/sum(d['weights'])/d['normalizers'][2]*sum(s['probability']for s in d['scenarios'])
 ans=math.inf;decision=None
 for (m,f),(left,px)in parts[0].items():
  for (l,h),(right,py)in parts[1].items():
   fleet=2*k-m-l
   # All connections preserve type. Their positive temporal offsets also
   # rule out a cycle covering every service of a given nonempty type.
   size=lambda a,b:min(2*min(a,b),max(0,a+b-1))
   if fleet<1 or fleet>d['fleet_limit']or max(m,l)>k-abs(f-h)or m+l>size(f,h)+size(k-f,k-h):continue
   val=left+right+cost*fleet
   if val<ans:ans=val;decision=dict(incoming=[m,l],full=[f,h],patterns=[px,py],fleet=fleet)
 assert decision is not None
 # Micro-passenger flooring is conservative. Guard residual conversion of
 # probabilities and underload normalization, then floor to 7 decimal digits.
 lb=max(0,math.floor((ans-1e-7*max(1,ans))*1e7)/1e7)
 store('rail-bound.json',dict(lower_bound=lb,relaxed_plan=decision,unrounded=ans))
 return lb,decision

def earliest(d,pats,links):
 # Link earliest compatible predecessors to latest same-type arrivals;
 # solve earliest-start difference constraints. Later independently validate
 # the connections rather than assuming these links meet the maximum turn.
 k=len(pats[0]);lo=np.asarray(d['departure_bounds'])[:,:,0].copy()
 hi=np.asarray(d['departure_bounds'])[:,:,1];turn=[]
 for x in (0,1):
  for typ in (0,1):
   m=links[x][typ]
   if not m:continue
   a=np.flatnonzero(np.array(pats[1-x])==typ)[:m]
   b=np.flatnonzero(np.array(pats[x])==typ)[-m:]
   if len(a)!=m or len(b)!=m:return
   turn.append((x,a,b,envelope(d,x,typ)))
 for _ in range(2*k+1):
  old=lo.copy()
  for x,a,b,gap in turn:lo[x,b]=np.maximum(lo[x,b],lo[1-x,a]+gap)
  for i in range(1,k):lo[:,i]=np.maximum(lo[:,i],lo[:,i-1]+d['head_min'])
  for i in range(k-2,-1,-1):lo[:,i]=np.maximum(lo[:,i],lo[:,i+1]-d['head_max'])
  if np.any(lo>hi+1e-8):return
  if np.array_equal(lo,old):return lo.tolist()

def upper(d,dec,deadline):
 import model_constraints as mc,solver_repaired as sr
 k=len(d['departure_bounds'][0]);req=max(0,2*k-d['fleet_limit']);peak='peak_day_boarding_layout' in d
 probs=np.array([s['probability']for s in d['scenarios']]);coef=np.array(d['weights'])/np.asarray(d['normalizers'])/sum(d['weights'])
 best=math.inf;plan=None;seen=set();checked=0
 def test(st,pt,rule='proportional'):
  nonlocal best,plan,checked
  if st is None or time.monotonic()>deadline-12:return
  key=(tuple(map(tuple,st)),tuple(map(tuple,pt)),rule)
  if key in seen:return
  seen.add(key)
  fleet,links,services=sr.matching(d,st,pt)
  if fleet>d['fleet_limit']:return
  comp,_,_=mc.rail_batch(d,st,pt,rule)
  grouped=np.column_stack((comp,np.full(len(probs),fleet)))
  value=float(probs@(grouped@coef));checked+=1
  if value<best:best=value;plan=dict(departures=st,short_patterns=pt,services=services,connections=links,fleet_used=fleet,boarding_rule=rule,boarding_overrides=[])
 initial=[q.tolist()for q in sr.construct_departures(d)]
 test(initial,[[0]*k]*2)
 for typ in (1,0):
  for total in sorted({req,req+1,req+2,sum(dec['incoming'])}):
   for r in sorted(range(max(0,total-k),min(k,total)+1),key=lambda r:abs(r-total/2)):
    links=[[0,0],[0,0]];links[0][typ]=r;links[1][typ]=total-r
    pt=[[typ]*k]*2;test(earliest(d,pt,links),pt)
 for val in [dec['patterns']]+[[[int((j%x)!=0)for j in range(k)]]*2 for x in (2,3,4,6,8)]+[[[int((j%x)==0)for j in range(k)]]*2 for x in (2,3,4,6,8)]:
  test(initial,val)
  for first in [req//2,dec['incoming'][0]]:
   second=req-first
   if min(first,second)<0:continue
   ratios=[sum(v)/len(v)for v in val]
   for shift in range(-2,3):
    n1=max(0,min(first,round(first*ratios[0])+shift));n2=max(0,min(second,round(second*ratios[1])-shift))
    links=[[first-n1,n1],[second-n2,n2]]
    test(earliest(d,val,links),val)
 if plan is None:return {}
 if not peak:
  # Refine linked candidates with single-service changes.
  for _ in range(2):
   for x in range(2):
    for i in range(k):
     if time.monotonic()>deadline-14:break
     st=plan['departures'];pat=[p[:]for p in plan['short_patterns']]
     pat[x][i]^=1;test(st,pat)
     for delta in [-30,-10,10,30]:
      trial=[s[:]for s in st];trial[x][i]+=delta
      lo,hi=d['departure_bounds'][x][i]
      if lo<=trial[x][i]<=hi and np.all(np.diff(trial[x])>=d['head_min'])and np.all(np.diff(trial[x])<=d['head_max']):test(trial,plan['short_patterns'])
  test(plan['departures'],plan['short_patterns'],'nearer_destination_first')
 if peak:
  r={'rail_boarding_plan':mc.pack_rail(plan),'objective_value':best}
 else:
  comp,dirs,_=mc.rail_batch(d,plan['departures'],plan['short_patterns'],plan['boarding_rule'],trace=True)
  sols=[]
  for z,sc in enumerate(d['scenarios']):
   group=comp[z].tolist()+[plan['fleet_used']]
   sols.append(dict(name=sc['name'],probability=sc['probability'],objective_value=float(group@coef),components=group,directions=[dirs[x][z]for x in (0,1)]))
  r={**plan,'scenario_solutions':sols,'objective_value':best}
 check=mc.check_solution(d,r)
 assert check['passed'],str(check)[:200]
 store('candidate.json',r);store('validation.json',check)
 return dict(upper_bound=math.nextafter(max(best,float(check['objective_recomputed']))+1e-9,math.inf),schedules_checked=checked)
def run(job,src,deadline):
 raw=json.loads(src.read_bytes(),parse_float=F)
 d=json.loads(src.read_bytes())
 lb,dec=bound(d,raw)
 print('DP bound',lb,dec,flush=True)
 out=dict(lower_bound=lb,method='Integer non-duplicating OD cut DP, full/short turnback cardinalities, cumulative underload envelopes and independently replayed timetable search')
 try:out.update(upper(d,dec,min(time.monotonic()+300,deadline)))
 except Exception:
  import traceback;traceback.print_exc()
 assert out.get('upper_bound',math.inf)>=lb and float(F(str(job['old']['upper_bound'])))>=lb
 return out

