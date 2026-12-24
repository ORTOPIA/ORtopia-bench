from frozen101 import *
import ecosdp477_bounds as b
from numba import njit
pid='P0477';d,a=load(pid)
def up(pc,p,v):
 w,L,mu,tr,D=b.stage(a,pc,p,v)
 costs=np.stack([b.upper_stage(D,w,tr,j) for j in range(5)])
 choice=np.argmin(costs,axis=0)
 return costs.min(axis=0),choice
@njit
def dp(profiles,cost,nxt,s0,v):
 T,V=profiles.shape
 out=np.zeros((T,V),np.int8)
 for i in range(V):
  N=cost.shape[1];X=np.zeros(N,np.int64);Y=np.zeros_like(X)
  route=np.empty((T,N),np.int32)
  for t in range(T-1,0,-1):
   for k in range(N):
    val=10**14;sel=-1
    for j in nxt[k]:
     if j<0:break
     if X[j]<val:val=X[j];sel=j
    route[t,k]=sel;Y[k]=cost[profiles[t,i],k]+val
   X,Y=Y,X
  s=s0
  for t in range(1,T):
   q=route[t,s];assert q>=0
   out[t,i]=v[q]-v[s];s=q
 return out
U=np.zeros_like(a['profile'],dtype=np.int8);U[0]=-a['initial_speed32']
for r in range(3,14):
 ids=np.flatnonzero(a['initial_speed32']==r)
 p,v=np.array([(i,k)for i in range(-40,41) for k in range(-20,21,4) if (i-k-r)%8==0]).T
 ix=np.flatnonzero((p==r)&(v==0)).item()
 nxt=np.full((len(p),10),-1,'i4')
 for i in range(len(p)):
  h=np.flatnonzero((p-p[i]==v+v[i])&(abs(v-v[i])<=16))
  nxt[i,:len(h)]=h
 pc=np.broadcast_to(np.arange(256)[:,None],(256,len(p)))
 c,code=up(pc,np.broadcast_to(p,pc.shape),np.broadcast_to(v,pc.shape))
 U[1:,ids]=dp(np.ascontiguousarray(a['profile'][:,ids]),c,nxt,ix,v)[1:]
p,v=b.states(d,a,U)
cost=0;split=np.empty_like(U)
for t in range(len(p)):
 cc,code=up(a['profile'][t],p[t],v[t]);split[t]=code;cost+=int(cc.sum())
print('cost',cost/1024,flush=True)
z=b.case.parameters(a)[0][a['profile']]*64
lower,hi,_,_=b.certified(d,a,U,split,z)
assert cost*32==hi
sol=dict(controls=U/16.,split=np.stack([np.choose(split[t,:,None],[b.split(i,D,w) for i in range(5)]) for t in range(len(p))for w,L,mu,tr,D in [b.stage(a,a['profile'][t],p[t],v[t])]])/512)
# D=L_int.T*(32*mu_int-2*[p+4v,...]), delta = D/512.
test=b.case.verify(d,a,sol)
print(test);assert test['passed'] and test['objective']<=cost/1024 and test['objective']>=cost/1024-6000
path=folder(pid)/'policy.npz';np.savez_compressed(path,**sol)
(path.parent/'primal.json').write_text(json.dumps(dict(upper=cost/1024,objective=test['objective'],sha256=sha(path.read_bytes()),passed=bool(test['passed']),scale=1024,ticks=cost),indent=1))
