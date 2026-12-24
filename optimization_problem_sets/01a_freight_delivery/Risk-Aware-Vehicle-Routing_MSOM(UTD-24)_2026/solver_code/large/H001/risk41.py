"""P0084. Aggregate four nonempty tours. Sum of positive parts dominates
positive part of sum in every scenario. All subtour cuts are for arbitrary
customer subsets, with minimum number of departures ceil(demand/capacity).
Each candidate dual is repaired across ALL directed arcs, including omitted
columns. Inactive internal-edge inequalities have nonpositive duals.
"""
import numpy as np, math, time,json,os,sys,warnings
from scipy.sparse import csr_matrix,vstack,hstack,eye,coo_matrix
from scipy.sparse.csgraph import connected_components
from scipy.optimize import linprog
from pathlib import Path
warnings.filterwarnings('ignore',message='Unrecognized options detected.*')
def arcs(a):
 xy=a['xy'];dx,dy=(xy[None]-xy[:,None]).transpose(2,0,1)
 dist=np.hypot(dx,dy)
 travel=dist+a['handling']
 direc=np.where(abs(dx)>=abs(dy),(dx<0).astype('i4'),2+(dy<0))
 d=(xy[:,0]>=.5).astype('i4')+2*(xy[:,1]>=.5)
 return dist,travel,4*d[:,None]+direc
def separate(G,need,Q,cuts):
 N=len(need);new=set();allv=np.arange(N)
 def test(ids):
  if 0 in ids:ids=np.setdiff1d(allv,ids,assume_unique=True)
  if len(ids)<2 or len(ids)>N-2:return
  key=tuple(sorted(ids.tolist()))
  if key in cuts or key in new:return
  required=(need[ids].sum()+Q-1)//Q
  if G[np.ix_(ids,ids)].sum()*.5>len(ids)-required+1.e-7:new.add(key)
 nz=np.triu(G>1+1.e-7,1).nonzero()
 for i,j in zip(*nz):test(np.array([i,j]))
 for thresh in [.000001,.02,.08,.15,.25,.36,.48,.55,.7,.9]:
  C=csr_matrix(G>thresh);k,lab=connected_components(C,directed=False)
  for v in range(k):
   ids=np.flatnonzero(lab==v)
   if len(ids)>1:test(ids)
 if len(new)<15:
  # Start from each pair and grow by maximum residual attachment.
  for st in range(1,N):
   mask=np.zeros(N,bool);mask[st]=True;w=G[st].copy();w[st]=-50;w[0]=-50
   val=2.;dem=need[st]
   for k in range(min(N-2,68)):
    j=w.argmax()
    if w[j]<.0001:break
    val+=2.-2*w[j];dem+=need[j];mask[j]=True;w+=G[j];w[j]=-50
    if val<2*((dem+Q-1)//Q)-1.e-7:test(np.flatnonzero(mask))
 return new
def solve(n,d,a,out,deadline):
 assert n=='P0084-large'
 N=len(a['xy']);K=d['vehicles'];T=d['scenarios'];Q=d['capacity'];weight=d['rho']/(T+1)
 req=np.r_[0,a['demand']];assert (K-1)*Q<req.sum()<=K*Q
 cap=np.ones(N);cap[0]=K
 raw,fee,cell=arcs(a)
 b=-K*(a['intercept']-d['tau'])
 allowed=np.zeros_like(raw,dtype=bool)
 allowed[np.arange(N)[:,None],np.argpartition(raw,14,axis=1)[:,:14]]=True
 allowed[0,:]=True;allowed|=allowed.T
 np.fill_diagonal(allowed,False)
 cut=set();lower=-1.e10
 for it in range(48):
  if time.time()>deadline-95:break
  i,j=np.where(allowed)
  ids=np.arange(len(i));a0=csr_matrix((np.ones(len(i)),(i,ids)),shape=(N,len(i)))
  a1=csr_matrix((np.ones(len(i)),(j,ids)),shape=(N,len(i)))
  eq=hstack((vstack([a0,a1]),csr_matrix((2*N,T))))
  risk=hstack([csr_matrix(a['severity'][:,cell[i,j]]*fee[i,j]),-eye(T)])
  sets=sorted(cut,key=len)
  if sets:
   lens=np.array(list(map(len,sets)))
   idx=np.concatenate(sets)
   C=csr_matrix((np.ones(len(idx)),idx,np.r_[0,np.cumsum(lens)]),shape=(len(sets),N))
   internal=C[:,i].multiply(C[:,j])
   ub=vstack([risk,hstack([internal,csr_matrix((len(sets),T))])])
   ubval=np.r_[b,lens-np.ceil(C@req/Q)]
  else:ub=risk;ubval=b
  res=linprog(np.r_[np.zeros(len(i)),np.full(T,weight)],A_ub=ub,b_ub=ubval,A_eq=eq,b_eq=np.tile(cap,2),
     method='highs-ds',options={'threads':1,'time_limit':80.,'dual_feasibility_tolerance':1.e-8})
  if not res.success:
   print('master failure',res.message,flush=True);break
  z=np.minimum(0.,res.ineqlin.marginals)
  z[:T]=np.maximum(z[:T],-weight+1.e-12)
  h,w=np.split(res.eqlin.marginals,2)
  maxerr=h[:,None]+w[None,:]+fee*(z[:T]@a['severity'])[cell]
  if sets:maxerr[i,j]+=internal.T@z[T:]
  np.fill_diagonal(maxerr,-np.inf)
  ext=(maxerr>1.e-8)&(~allowed)
  # Repair all individual outgoing prices downwards. Ignoring negative
  # internal prices for omitted edges only increases their residual.
  assert max(abs(z).max(),abs(h).max(),abs(w).max())<1000 and len(z)<50000
  debt=np.maximum(0,maxerr.max(axis=1))
  h=h-debt-2.e-8
  dual=float((h+w)@cap+z@ubval)-.00001
  if dual>lower:
   lower=dual
   np.savez_compressed(out/'arcprices84.npz',h=h,w=w,z=z,idx=idx if sets else np.zeros(0),lens=lens if sets else np.zeros(0))
  G=np.zeros_like(fee);G[i,j]=res.x[:len(i)];G+=G.T
  new=separate(G,req,Q,cut)
  print('iter',it,len(i),len(cut),round(res.fun,6),round(dual,6),round(lower,6),len(new),ext.sum(),flush=True)
  if not new and not ext.any():break
  cut.update(new)
  allowed|=ext
 assert lower>0
 # Separate all omitted prices once again using the stored certificate.
 with np.load(out/'arcprices84.npz',allow_pickle=False)as zz:
  h,w,z,idx,lens=[zz[k]for k in ['h','w','z','idx','lens']]
 assert np.max(z)<=0 and np.min(z[:T])>=-weight
 mx=h[:,None]+w[None,:]+fee*(z[:T]@a['severity'])[cell]
 v=float((h+w)@cap+z[:T]@b);left=0
 for size,y in zip(lens,z[T:]):
  ix=idx[left:left+size];left+=size
  assert len(set(ix))==size and min(ix)>0
  v+=float(y)*(size-math.ceil(int(req[ix].sum())/Q))
  mx[np.ix_(ix,ix)]+=float(y)
 np.fill_diagonal(mx,-np.inf)
 assert np.max(mx)<-1.e-8 and v>lower
 return dict(bound=lower,method='Capacity cuts and full directed pricing of scenario hinge support')

