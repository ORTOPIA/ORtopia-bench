from solve_network import *

def solve():
 m=model()
 A,D,B=[x["headways"][k] for k in ['arrival','departure','opposing']]
 H=int(x['horizon']);R=int(x['reward_per_accepted']);S=int(x['departure_flex_minutes']);T=int(x['extra_hold_minutes'])
 assert all(int(x[k])==1 for k in ('dwell_penalty_per_extra_minute','departure_penalty_per_minute','route_penalty_per_minute'))
 edge=lambda s,i:tuple(sorted(s[i:i+2]))
 def lag(a,b,d,e):
  return max(D,A+d-e) if a==b else d+B
 pax=defaultdict(list);tracks=defaultdict(list)
 for s in x['passenger']:
  for i,(d,a) in enumerate(s['scheduled']):
   pax[edge(s['route'],i)].append((s['train'],s['route'][i],d,a))
 V={};terms=[]
 for tr in x['freight']:
  train=tr['train'];window=tr['ideal'];V[train]={}
  for rid,r in enumerate(tr['routes']):
   st=r['route'];dur=r['running'];w=r['min_dwell']
   for i,l in enumerate(dur):assert x['travel_minutes']['/'.join(st[i:i+2])]==l
   profit=R-(sum(dur)-tr['ideal_running'])
   if profit<=0:continue
   # An individually nonprofitable train can be dropped without
   # invalidating any headway or reducing total objective.
   budget=profit-1;times=[];prefix=window;seq=[]
   for i,l in enumerate(dur):
    e=edge(st,i);u=st[i];lo=max(0,prefix-min(S,budget));hi=min(H-l,prefix+budget)
    avail=[t for t in range(lo,hi+1) if all(d>=t+lag(u,v,l,a-d) or t>=d+lag(v,u,a-d,l) for _,v,d,a in pax[e])]
    if not avail:break
    seq.append((e,u,l,avail))
    if i<len(w):prefix+=l+w[i]
   if len(seq)<len(dur):continue
   y=m.addVar(vtype=G.BINARY);shift=m.addVar(vtype=G.INTEGER,ub=min(S,budget));holds=[]
   for e,u,l,avail in seq:
    d=m.addVar(vtype=G.INTEGER,ub=avail[-1])
    a=[t for t in avail if t-1 not in avail];b=[t for t in avail if t+1 not in avail]
    o=m.addVars(len(a),vtype=G.BINARY);m.addConstr(o.sum()==y)
    m.addConstr(d>=q(o[i]*h for i,h in enumerate(a)));m.addConstr(d<=q(o[i]*h for i,h in enumerate(b)))
    tracks[e].append((train,y,u,d,l,avail[0],avail[-1]))
    times.append(d)
   m.addConstr(shift>=times[0]-y*window);m.addConstr(shift>=window*y-times[0])
   for i,a in enumerate(w):
    h=m.addVar(vtype=G.INTEGER,ub=min(T,budget))
    m.addConstr(times[i+1]==times[i]+(dur[i]+a)*y+h);holds.append(h)
   m.addConstr(shift+sum(holds)<=budget*y)
   terms.append(profit*y-shift-sum(holds))
   V[train][rid]=(y,st,dur,w,times,window,profit)
  m.addConstr(q(s[0] for s in V[train].values())<=1)
 for e,z in tracks.items():
  for (i,y,u,d,l,lo,hi),(j,b,v,t,n,a,h) in itertools.combinations(z,2):
   if i==j:continue
   p=lag(u,v,l,n);r=lag(v,u,n,l)
   if hi+p<=a or h+r<=lo:continue
   if lo+p>h:m.addConstr(t+r*b<=d+(h+r)*(1-y))
   elif a+r>hi:m.addConstr(d+p*y<=t+(hi+p)*(1-b))
   else:
    z0=m.addVar(vtype=G.BINARY)
    m.addConstr(t>=d+p*y-(hi+p)*(2-b-z0));m.addConstr(d>=t+r*b-(h+r)*(1-y+z0))
 m.setObjective(sum(terms),G.MAXIMIZE)
 def extract(fn):
  get=lambda v:round(fn(v))
  dec={};edges=defaultdict(list,{k:v.copy() for k,v in pax.items()});value=0
  for i,S_i in V.items():
   out=dec[str(i)]=dict(accepted=False)
   for rid,(y,st,dur,w,times,ideal,profit) in S_i.items():
    if not get(y):continue
    d=list(map(get,times));a=[t+l for t,l in zip(d,dur)]
    dwell=[v-u for v,u in zip(d[1:],a[:-1])];shift=abs(d[0]-ideal)
    assert shift<=S and all(l<=h<=l+T for h,l in zip(dwell,w)) and a[-1]<=H
    value+=profit-shift-sum(dwell)+sum(w)
    out.update(accepted=True,route_index=rid,departures=d,arrivals=a,station_times=[[None,d[0]]]+[[u,v] for u,v in zip(a[:-1],d[1:])]+[[a[-1],None]],dwell=dwell,delta=shift)
    for h,t in enumerate(d):edges[edge(st,h)].append((i,st[h],t,a[h]))
  for e,z in edges.items():
   z.sort(key=lambda row:row[2])
   for (i,u,d,a),(j,v,t,b) in itertools.combinations(z,2):
    assert i==j or t>=d+lag(u,v,a-d,b-t),(e,i,j,d,a,t,b)
  return dict(freight=dec,precedence={'/'.join(k):[z[0] for z in v] for k,v in edges.items()},unselected_times=0)
 run(m,extract,'Exact profit-trimmed freight disjunction MILP with passenger-domain filtering',safety=R*len(x['freight']))
