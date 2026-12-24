from frozen101 import *
import parcel347 as m
import numba as nb
pid='P0347';d,a=load(pid)
N=len(a['xy']);R=int(a['robot_limit'].sum());st=time.perf_counter()
assert (d['robot_load'],d['van_capacity'],d['van_unit'],d['truck_fixed'],d['robot_fixed'],d['robot_unit'])==(3,132,12,109,3.8,2.2)
lb=F(12*N+109*((N-2*R+131)//132))-F(68,5)*R
@nb.njit
def greedy(T,adj,ix,mode):
 n=len(ix)-1
 hit=np.zeros(n,np.bool_)
 used=np.zeros(len(T),np.bool_)
 count=0
 order=np.empty(n//3,np.int32)
 deg=ix[1:]-ix[:-1]
 heads=np.full(1+deg.max(),-1,np.int32)
 nxt=np.zeros(n,np.int32)
 prev=np.zeros(n,np.int32)
 for i in range(n):
  k=deg[i];nxt[i]=heads[k];prev[i]=-1
  if heads[k]>=0:prev[heads[k]]=i
  heads[k]=i
 while True:
  i=-1
  for k in range(1,len(heads)):
   if heads[k]!=-1:
    i=heads[k]
    break
  if i<0:break
  best=1e30;b=-1
  for pos in range(ix[i],ix[i+1]):
   t=adj[pos]
   if used[t]:continue
   v,w,y=T[t]
   score=deg[v]+deg[w]+deg[y]
   if mode==1:score=deg[v]*deg[w]*deg[y]
   if score<best:best=score;b=t
  assert b>=0
  order[count]=b;count+=1
  for pos in T[b]:
   for it in range(ix[pos],ix[pos+1]):
    t=adj[it]
    if used[t]:continue
    used[t]=1
    for v in T[t]:
     k=deg[v]
     x=prev[v];y=nxt[v]
     if x==-1:heads[k]=y
     else:nxt[x]=y
     if y!=-1:prev[y]=x
     deg[v]-=1;k-=1
     nxt[v]=heads[k];prev[v]=-1
     if heads[k]>=0:prev[heads[k]]=v
     heads[k]=v
 return order[:count]
answer=[]
for j,qty in enumerate(a['robot_limit']):
 idx=np.flatnonzero(m.valid_packages(d,a)&(a['zone']==j))
 xy=a['xy'][idx]
 _,tri=m.compatible_sets(xy,a['zone'][idx],d['distance']-1.e-8)
 adj=(np.argsort(tri.ravel(),kind='stable')//3).astype('i4')
 ix=np.r_[0,np.cumsum(np.bincount(tri.ravel(),minlength=len(xy)))].astype('i4')
 for mode in [0,1]:
  pick=greedy(tri,adj,ix,mode)
  print(j,len(tri),qty,len(pick),flush=True)
  if len(pick)>=qty:break
 assert len(pick)>=qty
 answer.append(idx[tri[pick[:qty]]])
triple=np.vstack(answer).astype('i4')
vans=(N-2*R+131)//132
# Verify every selected distance with a downward-safe slack and enforce the fleet caps.
assert len(triple)==R and np.unique(triple).size==3*R
mxd=max(np.linalg.norm(a['xy'][triple[:,i]]-a['xy'][triple[:,j]],axis=1).max()for i in range(3)for j in range(i))
assert mxd<1.38-1e-9
sol=dict(single=np.empty(0,'i4'),pair=np.empty((0,2),'i4'),triple=triple,vans=np.asarray(vans))
save(pid,d,a,sol,dict(method='Uniform fleet and workload lower bound attained by a disjoint triple packing',proved=True,lower=float(lb),upper=float(lb),exact_optimum=str(lb),parcels=N,robots=R,vans=int(vans),max_distance=float(mxd),runtime=time.perf_counter()-st))
