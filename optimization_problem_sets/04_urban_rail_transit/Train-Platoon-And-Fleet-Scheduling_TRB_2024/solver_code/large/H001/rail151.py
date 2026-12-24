from frozen101 import *
import platoon151 as m
import heapq
pid='P0151';d,a=load(pid)
dr=a['direction'];H=d['horizon'];base=a['duration'];head=d['headway'];start=np.zeros(len(dr),int);form=np.zeros_like(start);P=a['initial']
o=a['origin'];v=a['dest'];ns=base.shape[1]
T=base[:,:-1].sum(axis=1)+d['turnaround']
assert min(T)>0 and np.all(a['extra']>=0) and np.min(a['rate'])>0
cum=np.zeros((len(dr),len(o)));prefix=np.c_[np.zeros(2,dtype=int),np.cumsum(base[:,:-1],axis=1)]
def offset(k):return prefix[k,o]+d['dwell']
def arrive(k,time):return m.arrivals(d,a['rate'][k],np.array(time)+offset(k))
# timetable envelope. Shared block and formation competition omitted.
times=[[],[]];LB=0
S=10**6
# For the r-th UNIT going out, r-initial units must have arrived, possibly two per train.
# The ith opposite-direction unit cannot arrive before its departure envelope plus travel.
U=np.zeros((2,len(dr)+1),int)
assert np.all(base[:,0]==base.max(1))
for r in range(1,len(dr)+1):
 for k in range(2):
  U[k,r]=max(1+((r-1)//2)*(base[k,0]+head),0 if r<=P[k]else U[1-k,r-P[k]]+T[1-k])
for pos,k in enumerate(dr):
 r=len(times[k])
 t0=1 if r==0 else times[k][-1]+int(base[k].max())+head
 t0=max(t0,U[k,r+1])
 times[k].append(t0)
 candidates={}
 for units in range(r+1,2*(r+1)+1):candidates[max(t0,U[k,units])]=units
 best=10**18
 for minute,units in candidates.items():
  dm=np.floor(arrive(k,int(minute))*S-1e-3).astype('i8')
 # strongest union of independent bottleneck cuts for this prefix.
 # dual prices 1 on selected cuts, unserved >= all crossing OD volumes - aggregate segment capacity.
  cap=units*d['unit_capacity']*S
  weights=np.zeros((ns,ns),'i8')
  weights[o,v]=dm
 # covered by adding cut j after cut i if origin>i, origin<=j, dest>j
  W=weights[:,::-1].cumsum(1)[:,::-1].cumsum(0)
  opt=np.zeros(ns,'i8')
  for j in range(ns-1):
   opt[j+1]=np.max(opt[:j+1]+W[j,j+1]-np.r_[0,W[:j,j+1]]-cap)
  best=min(best,int(opt.max()))
 LB+=best
# constructive rolling dispatch; all single units
queue=[[1]*int(z) for z in P];taken={int(j):[] for j in a['single']};last=[-50,-50]
remain=[list(np.flatnonzero(dr==k))for k in range(2)]
def earliest(k):
 if not remain[k]or not queue[k]:return H+1000
 t=max(queue[k][0],last[k]+int(base[k].max())+head)
 while True:
  old=t
  for e,table in taken.items():
   h=e if k==0 else ns-2-e
   for st,en in table:
    if t+prefix[k,h]<en+head and t+prefix[k,h+1]+head>st:
     t=int(en+head-prefix[k,h])
  if old==t:return t
for z in range(len(dr)):
 t,k=min((earliest(k),k) for k in range(2));assert t+base[k].sum()<=H
 idx=remain[k].pop(0);start[idx]=last[k]=t
 heapq.heappop(queue[k]);heapq.heappush(queue[1-k],t+int(T[k]))
 for e,table in taken.items():
  h=e if k==0 else ns-2-e;table.append((t+prefix[k,h],t+prefix[k,h+1]))
for k in range(2):
 prev=np.zeros(len(o))
 for i in np.flatnonzero(dr==k):
  arrivals=arrive(k,start[i])
  # A unit of passenger volume on the shortest OD consumes one segment, first preference.
  onboard=np.zeros(ns)
  cur=prev.copy()
  for length in range(1,ns):
   ids=np.flatnonzero(v-o==length)
   if onboard.min()>=d['unit_capacity']-1e-7 or length>8:break
   for z in ids:
    flow=min(max(0,d['unit_capacity']-onboard[o[z]:v[z]].max()),arrivals[z]-prev[z])
    cur[z]+=flow;onboard[o[z]:v[z]]+=flow
  prev=cum[i]=cur
sol=dict(start=start,formation=form,boarded_total=cum)
q=m.verify(d,a,sol);print(start.max(),LB/S,q)
assert q['passed']
save(pid,d,a,sol,dict(lower=LB/S,upper=q['objective']+.01,proved=False,earliest=times))
