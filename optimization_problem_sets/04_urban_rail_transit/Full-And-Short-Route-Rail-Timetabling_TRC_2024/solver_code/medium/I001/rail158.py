import math,time,json
from fractions import Fraction as F
import numpy as np

def obligatory(d,x):
    K=len(d['departure_bounds'][x]);C=d['capacity'];T=C*d['load_lb']
    assert T<=C
    n=d['n'];A,B=d['short_sections'][x]
    inside=(np.arange(n-1)>=A)&(np.arange(n-1)<B)
    S=d['slot_edges'];P=len(d['scenarios'])
    OD=np.array([s['od_by_slot'][x]for s in d['scenarios']],float)
    assert OD.min()>=0 and np.tril(OD).max()==0
    lower=min(r[0]for r in d['departure_bounds'][x]);upper=max(r[1]for r in d['departure_bounds'][x])
    off=np.asarray(d['offsets'][x])
    # Outward time discretization. Permit all points of every bin for
    # the upper envelope; round each lower-envelope start downward.
    width=1
    times=np.arange(lower,upper+1e-7,width)
    assert d['head_min']%width==0
    step=int(d['head_min']//width)
    def demand(t):
        elapsed=np.clip((t[:,None,None]+off[None,:,None]-S[:-1])/np.diff(S),0,1)
        return np.einsum('uix,pxij->upij',elapsed,OD,optimize=False)
    # For each batch of scenarios, L(i,c) is a lower bound on cumulative
    # passengers crossing segment i with destination beyond c at this
    # departure. E(i) is cumulative excess above the load target, before
    # subtracting one target for each allowed extra short train.
    def propagate(lower,upper,short):
        M=len(times);Q=lower.shape[1]
        start,end=(A,B) if short else (0,n-1)
        L=np.zeros((M,Q,n-1))
        H=np.zeros_like(L)
        P0=np.zeros_like(L)
        if short:lower[:,:,:,B+1:]=0.
        # All eligible arrivals originating at each station, categorized
        # by whether their destination is past the indicated cut.
        after=np.cumsum(lower[:,:,:,::-1],axis=3)[:,:,-n:,:-1][:,:,:,::-1]
        # A passenger who crosses segment i and ends at or before c must
        # have boarded at an origin <=i. Transfers preserve destination.
        before=upper.cumsum(axis=2).cumsum(axis=3)
        diag=np.arange(n-1)
        short_od=before[:,:,:-1,:-1]-before[:,:,diag,diag][:,:,:,None]
        rec=np.zeros((K+1,Q,n-1))
        reachable=0
        for f in range(1,K+1):
            if not short:upstream=0.
            else:upstream=0.
            for i in range(start,end):
                # If the service is not saturated, every eligible arrival
                # has boarded. For a full service this includes transfers
                # at B from all previous short turns; in the saturating
                # case the universal upsteam carryover may fail only at B.
                clear=upstream+after[:,:,i,i:]
                saturated=L[:,:,i]+C
                carried=np.maximum(0.,saturated[:,:,None]-short_od[:,:,i,i:])
                if i!=B:carried=np.maximum(carried,upstream)
                through=np.minimum(clear,carried)
                # For cut i itself no passenger just alighting can count.
                through[:,:,0]=np.minimum(clear[:,:,0],saturated)
                L[:,:,i]=through[:,:,0]
                H[:,:,i]=np.minimum(H[:,:,i]+(C-T),np.maximum(H[:,:,i],clear[:,:,0]-f*T))
                H[:,:,i]=np.maximum(H[:,:,i],L[:,:,i]-f*T)
                upstream=through[:,:,1:]
            # Conditional intervals have integer index separation >=step.
            # Minimize each component independently over earlier bins.
            # The f-th full-service train must come no earlier than
            # train f. Respect all subsequent maximum headway limits.
            earliest=max(a-max(0,i-f+1)*d['head_max'] for i,(a,b) in enumerate(d['departure_bounds'][x]))
            valid=max((f-1)*step,int(np.searchsorted(times+width,earliest-1e-6)))
            valid=max(reachable,valid);reachable=valid+step
            rec[f]=H[valid:].min(axis=0)
            if f<K:
                for array in (L,H):
                    array[valid+step:]=np.minimum.accumulate(array[valid:-step],axis=0)
                    array[:valid+step]=0
        return rec
    out=[]
    for begin in range(0,P,1):
        block=OD[begin:begin+1]
        def subtotal(t):
            elapsed=np.clip((t[:,None,None]+off[None,:,None]-S[:-1])/np.diff(S),0,1)
            return np.einsum('uix,pxij->upij',elapsed,block,optimize=False)
        low=subtotal(times);high=subtotal(times+width)
        full=propagate(low,high,False)
        direct=propagate(low,high,True)[K]
        for f in range(K+1):
            full[f]=np.maximum(np.maximum(0.,full[f]-inside*(K-f)*T),direct)
        out.append(full)
    ans=np.maximum(0.,np.concatenate(out,axis=1)-1e-5)
    return ans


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
 opp=np.array([row[0] for row in d['departure_bounds'][1-x]],float)
 for i in range(1,k):opp[i]=max(opp[i],opp[i-1]+head-1e-7)
 for i in range(k-2,-1,-1):opp[i]=max(opp[i],opp[i+1]-span-1e-7)
 def thresh(m,e):return max(pk+(m-1)*head,opp[m-1])+e if m>0 else -np.inf
 base=np.maximum.accumulate(np.array([v[0]for v in bounds])-np.arange(k)*head)+np.arange(k)*head
 # Earlier maximum headway also limits how late later trains can be.
 for i in range(k-2,-1,-1):base[i]=max(base[i],base[i+1]-span-1e-7)
 inside=set(range(A,B))
 # In any prefix, total covered flow across each cut cannot exceed the sum
 # of demands already present, even if each uses the best service available.
 # A short service necessarily has zero load outside its service interval.
 od=np.asarray([s['od_by_slot'][x]for s in S]);edges=np.asarray(d['slot_edges']);offset=np.asarray(d['offsets'][x])
 # Each downstream latest departure imposes a backward upper bound.
 latest=np.array([v[1]for v in bounds],float)
 for i in range(k-2,-1,-1):latest[i]=min(latest[i],latest[i+1]-head+1e-7)
 times=latest[:,None]+offset[None,:]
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
 # Perturb contiguous train blocks while respecting every headway/window.
 rng=np.random.default_rng(622004)
 for r in range(14800 if k<32 else 3200):
  if time.monotonic()>deadline-35:break
  x=int(rng.integers(2));i=int(rng.integers(k))
  j=min(k,i+int(rng.choice((1,2,3,6,9,14))))
  trial=[list(v) for v in plan['departures']];pt=[list(v) for v in plan['short_patterns']]
  if r%7==0:
   for t in range(i,j):pt[x][t]^=1
  else:
   a=int(rng.choice((-1,1)))*int(rng.choice([1,3,5,10,15,30,60]))
   for t in range(i,j):trial[x][t]+=a
   if any(not (d['departure_bounds'][x][t][0]<=trial[x][t]<=d['departure_bounds'][x][t][1]) for t in range(i,j)):continue
   z=np.diff(trial[x])
   if np.min(z)<d['head_min'] or np.max(z)>d['head_max']:continue
  test(trial,pt,'nearer_destination_first' if r%7==0 else 'proportional')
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
 return dict(solution=r,upper_bound=math.nextafter(max(best,float(check['objective_recomputed']))+1e-9,math.inf),schedules_checked=checked)

def solve(instance_json,deadline):
    raw=json.loads(instance_json,parse_float=F)
    d=json.loads(instance_json)
    lo,plan=bound(d,raw,obligatory)
    if time.monotonic()<deadline-30:
        new=upper(d,plan,deadline-6)
        if new and new['upper_bound']>=lo-1e-6:
            return new
