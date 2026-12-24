from patch433 import *
from block162 import strict
# Replace exact cover rows by their differences in each provisional order.
# Each interval is then a flow arc and every interrupted interval has paired
# flow jumps. Keep every old route in the local neighborhood, and include
# other registered columns from a contiguous cover of any chosen order.
from scipy.sparse import vstack
def run(budget):
 start=time.monotonic()
 orders=np.load('path433.npz')['orders'][:17]
 sol=np.array(json.loads(P('replicate162/candidate.json').read_bytes())['decisions']['selected_columns'],np.int32)
 rng=np.random.default_rng(1624433)
 ranks=np.argsort(orders,axis=1)
 xx=np.where(seq<0,n,seq)
 z=np.r_[np.arange(n),n];low=[];high=[];a=np.arange(m)
 for i,rank in enumerate(ranks):
  arr=np.r_[rank,n][xx]
  low.append(arr.min(1));arr[xx==n]=-1;high.append(arr.max(1))
 low=np.array(low);high=np.array(high)
 linear=(high-low+1)==size
 print('intervals',linear.sum(axis=1).tolist(),flush=True)
 dual=np.array(json.loads(P('complete433/dual.json').read_bytes())['prices'])/1.e5
 gap=cost-C.T@dual
 def go(it,order,take,mode):
  used=seq[take];used=used[used>=0];takeval=cost[take].sum()
  mask=np.zeros(n,np.int16);mask[used]=1
  idx=orders[order][mask[orders[order]]!=0]
  candidates=np.flatnonzero((C.T@mask==size)&valid)
  L=C[:,candidates][idx,:].astype(np.float64).tocsr()
  H=L-vstack([csc_matrix((1,len(candidates))),L[:-1]],format='csr')
  H.eliminate_zeros()
  deg=H.getnnz(axis=0)
  active=(deg<=2)|np.isin(candidates,take)
  if mode==0:active|=deg<=4
  elif mode==1:active|=(size[candidates]>=18)&(gap[candidates]<18000)
  elif mode==2:active|=linear[rng.choice([5,6,8,9,10]),candidates]
  elif mode==3:active|=gap[candidates]<rng.integers(2500,14500)
  elif mode==4:active|=deg<=8
  elif mode==5:active|=rng.random(len(deg))<.19
  elif mode==6:active[:]=True
  A=H[:,active];cols=candidates[active];b=np.zeros(len(idx));b[0]=1.
  # Duplicated support is impossible since the grade at every position is one.
  mx=min(3.8 if mode in (4,6)else 1.9,start+budget-time.monotonic())
  if mx<.2:return take
  q=milp(cost[cols],integrality=np.ones(len(cols),np.uint8),bounds=Bounds(0.,1.),constraints=LinearConstraint(A,b,b),options={'threads':1,'time_limit':mx,'presolve':True,'mip_rel_gap':0.,'random_seed':162031+it})
  if it%5==0 or q.x is not None and q.fun<takeval-.5:print('trial',it,order,len(take),len(cols),len(idx),mode,int(takeval),q.fun,q.status,round(time.monotonic()-start,2),flush=True)
  if q.x is not None and q.fun<takeval-.5:
   hit=cols[q.x>.5]
   assert np.all(C[:,hit].sum(1).A.ravel()==mask)
   if cost[hit].sum()<takeval:return hit
  return take
 for it in range(5000):
  if time.monotonic()-start>=budget:break
  order=int(rng.choice([7,7,7,7,7,7,6,8,5,10]))
  roi=int(rng.choice([9,11,12,13,14,16,17,18,23]))
  key=np.array([np.median(ranks[order][seq[t,:size[t]]])for t in sol])
  anchors=np.argsort(-(gap[sol]+20000.)*(.10+rng.random(len(sol))))
  pivot=anchors[int(rng.integers(0,65))]
  # Use a band in the order most consistent with these selected columns.
  choose=np.argsort(np.abs(key-key[pivot]))[:roi]
  take=sol[choose];s=go(it,order,take,it%7)
  if cost[s].sum()>=cost[take].sum():continue
  sol=np.r_[np.delete(sol,choose),s];v=cost[sol].sum()
  name='flow162-'+str(v);assert save(name,sol)==v and strict(name)==v
  print('improved',v,len(sol),flush=True)
 print('done',cost[sol].sum(),len(sol))
if __name__=='__main__':run(int(sys.argv[1]))