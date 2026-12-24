from utils154 import *
from numba import njit
import ltl460 as m
pid='P0460';d,a=load(pid)
layers,_,_=m.layout(d,a);N,E=m.dimensions(d,a)
X=np.empty(E,'i4');Y=np.empty(E,'i4');R=np.empty(E,'i4');j=0
at=[0]
for day,ix,tar,reward,age in m.blocks(d,a):
 if day>=len(at):at.append(j)
 e=j+len(ix);X[j:e]=ix;Y[j:e]=tar;R[j:e]=reward;j=e
at=np.array(at+[j]);assert E==j
assert d['discount_numerator']==7 and d['discount_denominator']==8 and d['arrival_denominator']==16
assert np.all(a['arrival_mass'].sum(axis=1)==16)
P=a['arrival_mass'].astype('i8')
S=1<<45
assert 128*8*(int(np.max(abs(R)))*S+1)<2**63-1
@njit
def opt(X,Y,R,P,at):
 V=np.zeros(N,'i8');pol=np.zeros(N,'i4');val=np.zeros(E,'i8')
 for rnd in range(18):
  old=V.copy()
  for day in range(19,-1,-1):
   q=P[(day+1)%20]
   for t in range(at[day],at[day+1]):
    i=X[t];k=Y[t]
    v=S*R[t]+(7*(q[0]*V[k]+q[1]*V[k+1]+q[2]*V[k+2]))//128
    val[t]=v
    if t<at[day]+sizes[day] or v>V[i]:
     pol[i]=t;V[i]=v
  # Reset each state's value to the first action on day index instead.
  if rnd>0 and np.max(np.abs(old-V))<2:break
 return V,pol
@njit
def exact(X,Y,R,P,at,V):
 values=np.empty(E,'i8')
 best=np.full(N,-(1<<62),'i8')
 pol=np.zeros(N,'i4')
 for day in range(20):
  q=P[(day+1)%20]
  for t in range(at[day],at[day+1]):
   i=X[t];k=Y[t]
   v=128*S*R[t]+7*(q[0]*V[k]+q[1]*V[k+1]+q[2]*V[k+2])
   values[t]=v
   if v>best[i]:pol[i]=t;best[i]=v
 return values,best,pol
sizes=np.array([l['size'] for l in layers]); V,pol=opt(X,Y,R,P,at)
values,best,pol=exact(X,Y,R,P,at,V)
gap=best-128*V;dev=int(abs(gap).max())
print('dev',dev,'v',V[1]/S,flush=True)
valid=best[X]-values<=14*dev
alt=np.flatnonzero(valid&(np.arange(E)!=pol[X]))
print('alt',len(alt))
seen=np.zeros(N,bool);seen[1]=1
for _ in range(300):
 orig=seen.sum()
 nxt=Y[pol[seen]]
 for j in range(3):seen[nxt+j]=1
 if seen.sum()==orig:break
print(seen.sum(),len(alt[seen[X[alt]]]),flush=True)
all_count=len(alt)
for t in alt[:8]:
 i=X[t];print(i,R[t],Y[t],R[pol[i]],Y[pol[i]],int(best[i]-values[t]))


@njit
def refine(policy,Y,R,day,ids):
 labels={};res=np.empty_like(ids);count=0
 for i in range(len(policy)):
  k=policy[i];j=Y[k]
  key=(day[i],R[k],ids[j],ids[j+1],ids[j+2])
  if key not in labels:labels[key]=count;count+=1
  res[i]=labels[key]
 return res,count
day=np.repeat(np.arange(20),sizes)
ids=day
for step in range(100):
 ids2,cnt=refine(pol,Y,R,day,ids)
 if np.array_equal(ids,ids2):break
 ids=ids2
print('refinement',cnt,step)
p=pol[X[alt]];ok=R[alt]==R[p]
for k in range(3):ok&=ids[Y[alt]+k]==ids[Y[p]+k]
print('remaining',np.sum(~ok))
for i in np.where(~ok)[0][:8]:print(X[p[i]],R[alt[i]],Y[alt[i]],R[p[i]],Y[p[i]],int(best[X[p[i]]]-values[alt[i]]))



assert np.array_equal(ids,ids2)
from collections import defaultdict
def tie(t,k):
 agg={};val=0
 block=int(day[X[t]])
 def push(m,t,q,w):
  for j in range(3):m[ids[Y[t]+j]]+=7*w*int(P[q,j])
 first=defaultdict(int)
 push(first,t,(block+1)%20,1);push(first,k,(block+1)%20,-1)
 val=int(R[t])-int(R[k]);agg=first
 for h in range(1,22):
  new=defaultdict(int)
  val*=128
  for sid,w in agg.items():
   if not w:continue
   j=pol[rep[sid]]
   val+=w*int(R[j])
   push(new,j,(block+h+1)%20,w)
  if not any(new.values()):return h if val==0 else -1
  agg=new
  if len(new)>10000:return -2
 return -3
rep=np.empty(cnt,'i4');rep[ids]=np.arange(N)
tests=[tie(alt[i],p[i])for i in np.where(~ok)[0]]
from collections import Counter
print(Counter(tests))


assert step<99 and all(v>=1 for v in tests)
assert d['initial_origin']==0 and np.array_equal(X[pol],np.arange(N))
# Rebuild discounted occupation measure in the original action numbering.
mass=np.zeros(N);mass[1]=1
sl=mass.copy();nextrow=Y[pol]
for t in range(310):
 source=t%20
 ids0=slice(layers[source]['start'],layers[source]['start']+sizes[source])
 dest=(source+1)%20
 ids1=slice(layers[dest]['start'],layers[dest]['start']+sizes[dest])
 v=np.bincount(nextrow[ids0]-layers[dest]['start'],weights=sl[ids0],minlength=sizes[dest])
 sl[ids1]=sum((7*int(P[dest,k])/128)*np.roll(v,k) for k in range(3))
 mass[ids1]+=sl[ids1]
sel=np.where(mass>0)[0];sel=sel[np.argsort(pol[sel])]
sol=dict(dispatch_action=pol[sel],discounted_mass=mass[sel])
replay=m.verify(d,a,sol)
assert replay['passed']
np.savez_compressed(dr/'solution460.npz',**sol)
np.savez_compressed(dr/'policy460.npz',stationary_policy=pol)
lb=F(int(V[1])*16-dev,S*16)
ub=F(int(V[1])*16+dev,S*16)
save_result(pid,float(np.nextafter(float(lb),-np.inf)),float(np.nextafter(float(ub),np.inf)),True,'全状态折扣 Bellman 严格优势与精确同值类消元','精确最优值由保存的最优策略与折扣线性系统给出，浮点占用测度另过原检查器。',lower_exact=str(lb),upper_exact=str(ub),states=N,actions=E,discount='7/8',verified_ties=all_count,one_more_step=len(tests),classes=cnt,residual_numerator=dev,residual_denominator=128*S,proof='proof.md',verification=replay,policy_sha256=sha((dr/'policy460.npz').read_bytes()),solution_sha256=sha((dr/'solution460.npz').read_bytes()))

