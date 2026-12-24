from seed import *
@njit
def enumerate_local(ids,load,travel,early,late,energy,price,maxrc,lim,relax,slack):
 n=len(ids);W=24;laststop=len(energy)-1
 c=np.empty((n,n+1))
 for i,u in enumerate(ids):
  for j,v in enumerate(ids):c[i,j]=energy[u,v]-price[v] if i!=j else 1.e12
  c[i,n]=energy[u,laststop]
 # best remaining costs by exact residual capacity, with one-step lookback
 F=np.full((25,n),1.e9);G=F.copy();arg=np.full((25,n),-1,np.int32)
 for r in range(W+1):
  for i,ui in enumerate(ids):
   if r<=slack:F[r,i]=c[i,n]
   for j,uj in enumerate(ids):
    z=r-load[uj]
    if z<0 or j==i:continue
    v=c[i,j]+(F[z,j] if arg[z,j]!=i else G[z,j])
    if v<F[r,i]:
     G[r,i]=F[r,i];F[r,i]=v;arg[r,i]=j
    elif v<G[r,i]:G[r,i]=v
 # Precompute promising successors; stop as soon as optimistic extension exceeds budget.
 order=np.empty((25,n,n),np.int16);J=np.empty((25,n,n))
 for r in range(25):
  for i in range(n):
   v=np.full(n,1.e15)
   for j,uj in enumerate(ids):
    h=r-load[uj]
    if h>=0 and j!=i:v[j]=c[i,j]+(F[h,j] if arg[h,j]!=i else G[h,j])
   z=np.argsort(v);order[r,i]=z;J[r,i]=v[z]
 visited=np.zeros(n,np.uint8);pos=np.zeros(27,'i4');path=pos.copy()
 T=np.zeros(27);rc=np.zeros(27);cost=np.zeros(27);left=np.zeros(27,'i4')
 out=np.full((lim,17),-1,'i4');vals=np.zeros(lim)
 total=0;prefix=0;k=0;left[0]=24
 while k>=0:
  r=left[k];j=pos[k];pos[k]+=1
  if j==n or (k and rc[k]+J[r,path[k],j]>maxrc):
   if k>0:visited[path[k]]=0
   k-=1;continue
  if k==0:
   i=j;prev=0
  else:
   i=order[r,path[k],j];prev=ids[path[k]]
  if visited[i]:continue
  v=ids[i];h=r-load[v]
  if h<0:continue
  xt=max(T[k]+travel[prev,v],early[v])
  if xt>late[v]+1.e-8:continue
  val=cost[k]+energy[prev,v];red=rc[k]+energy[prev,v]-price[v]
  if red+F[h,i]>maxrc:continue
  if h<=slack and red+energy[v,laststop]<maxrc and xt+travel[v,laststop]<=late[laststop]+1.e-8:
   if total==lim or k>=out.shape[1]:return out[:total],vals[:total],prefix,False
   for l in range(k):out[total,l]=path[l+1]
   out[total,k]=i;vals[total]=val+energy[v,laststop];total+=1
  if h>0:
   k+=1;T[k]=xt;path[k]=i;left[k]=h;visited[i]=1;cost[k]=val;rc[k]=red;pos[k]=0;prefix+=1
   if prefix>700000:return out[:total],vals[:total],prefix,False
 return out[:total],vals[:total],prefix,True

import time
def test(rows,cand,threshold=1.3,lim=180000,maxtime=1.,allowextra=False):
 seq=[rows[h] for h in cand]
 idx=np.array(sum(seq,[]),np.int64)
 ids=idx+1
 dem=q[idx].sum();spare=24*len(seq)-dem
 old=cost(seq)
 v=P0/S
 ts=time.time()
 out,values,prefix,ok=enumerate_local(ids,np.r_[0,q,0],travel,early,late,energy,np.r_[0,v,0],threshold,60002,1,24 if allowextra else spare)
 if len(out)>60000:
  out,values,prefix,ok=enumerate_local(ids,np.r_[0,q,0],travel,early,late,energy,np.r_[0,v,0],threshold*.48,42000,1,24 if allowextra else spare)
 if len(out)==0:return 0.,None,[]
 # Unique customer sets; keep the best feasible ordering for each combination.
 mask=np.sort(out,axis=1);keys=mask.view(np.dtype((np.void,mask.dtype.itemsize*mask.shape[1]))).reshape(-1)
 mark=np.argsort(values);_,ix=np.unique(keys[mark],return_index=True);w=mark[ix]
 out2=out[w];costs=values[w]
 rev={u:i for i,u in enumerate(idx)}
 extra=np.full((len(seq),17),-1,np.int32)
 for h,r in enumerate(seq):extra[h,:len(r)]=[rev[k]for k in r]
 out2=np.vstack([out2,extra]);costs=np.r_[costs,[value(r)for r in seq]]
 h,k=np.nonzero(out2>=0);m=len(costs)
 A=sparse.coo_matrix((np.ones(len(h)),(out2[h,k],h)),shape=(len(idx),m)).tocsc()
 rc=costs-A.T@v[idx]
 if not allowextra:
  A=sparse.vstack([A,np.ones(m)],format='csc');rhs=np.r_[np.ones(len(idx)),len(seq)]
 else:rhs=np.ones(len(idx))
 mid=time.time()
 opts=dict(threads=1,time_limit=.8)
 res=linprog(rc,A_eq=A,b_eq=rhs,bounds=(0,None),method='highs-ds',options=opts)
 if not res.success:return 0,None,[-1]
 gap=old-v[idx].sum()-res.fun
 if gap<1.e-5:return 0,None,[len(idx),len(out),m,ok,round(gap,3)]
 # Screen columns on a second, local dual. No candidate may be reported as a global bound.
 reduced=rc-A.T@res.eqlin.marginals;ix=reduced<gap+1.e-6
 if ix.sum()>4000:
  # Restrict to cheap reduced-cost combinations, retaining the current full cover.
  ix[:]=False;ix[np.argpartition(reduced,2750)[:2750]]=True;ix[-len(seq):]=True
 opts=dict(threads=1,time_limit=maxtime,presolve=False,mip_rel_gap=1.e-6,objective_bound=old-v[idx].sum()-1.e-6)
 sub=milp(rc[ix],integrality=1,bounds=Bounds(0,1),constraints=LinearConstraint(A[:,ix],rhs,rhs),options=opts)
 log=[len(idx),len(out),m,ok,round(gap,3),ix.sum(),sub.status,round(mid-ts,2),round(time.time()-mid,2)]
 if sub.x is None:return 0,None,log
 picks=np.flatnonzero(ix)[sub.x>.5];target=[idx[z[z>=0]].tolist()for z in out2[picks]]
 gain=old-cost(target)
 assert sorted(sum(target,[]))==sorted(idx.tolist())
 if gain>1.e-6:return gain,target,log
 return 0,None,log

def run(seconds,initial=routes,seed=158182):
 now=time.time();rng=np.random.default_rng(seed);seen=set();rows=list(initial)
 value0=cost(rows)
 for it in range(120000):
  if time.time()-now>seconds:break
  xy0=np.array([np.mean(xy[np.array(row)+1],axis=0)for row in rows])
  extra=np.array([value(r)-P0[r].sum()/S for r in rows])
  if it%2==0:anchor=rng.choice(len(rows),p=(np.maximum(.02,extra)**1.5)/(np.maximum(.02,extra)**1.5).sum())
  else:anchor=int(np.argsort(-extra)[(it//2)%len(rows)])
  focus=xy0[anchor] if it%3 else xy[rng.choice(rows[anchor])+1]
  d1=np.linalg.norm(xy0-focus,axis=1)
  size=[7,8,10,11,13,9,8,6][it%8]
  cnt=len(rows)
  if it%5==0:
   pts=xy[np.array(rows[anchor])+1]
   d1=np.array([np.min(cdist(pts,xy[np.array(r)+1]))for r in rows])+.25*d1
  if it%4:d1*=rng.uniform(.67,1.33,len(rows))
  d1[anchor]=-1
  cand=tuple(sorted(map(int,np.argsort(d1)[:size])))
  key=tuple(tuple(rows[h])for h in cand)
  if key in seen:continue
  seen.add(key)
  gain,new,log=test(rows,cand,threshold=(.68 if size<=9 else .5)*rng.uniform(.6,1.25),maxtime=.36 if size<10 else .64,allowextra=False)
  if it<4 or not it%125:print('attempt',it,cand,log,'elapsed',round(time.time()-now,2),flush=True)
  if gain>1.e-6:
   rows=[r for j,r in enumerate(rows)if j not in cand]+new
   print('improvement',it,gain,cost(rows),len(rows),flush=True)
   assert len(rows)<=K and cost(rows)<value0-1.e-6
   x=np.array(sum(([0]+[z+1 for z in r]for r in rows),[]))
   y=np.array(sum((([z+1 for z in r]+[N+1])for r in rows),[]))
   np.savez_compressed('wide159.npz',origin=x,destination=y)
 return rows
if __name__=='__main__':
 import seed
 file=sys.argv[1] if len(sys.argv)>1 else 'better159.npz'
 src=dict(np.load(file));seed.child=dict(zip(src['origin'],src['destination']))
 run(float(sys.argv[2]) if len(sys.argv)>2 else 130,seed.unpack(src),int(sys.argv[3])if len(sys.argv)>3 else 78182)
