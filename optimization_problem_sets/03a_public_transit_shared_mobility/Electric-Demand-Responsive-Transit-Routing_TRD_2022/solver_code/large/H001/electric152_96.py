"""Electric 240-request simultaneous time, activation and load-energy pricing.
One distance unit with q passengers costs 1+(11/60)*(.7+.11*q).
If a trip is followed by another at the same depot, e+e'<=52+1.8*gap.
Use two inventories of available vehicles by time, before and after
transforming vehicle ready times with this two-trip energy inequality.
Rounding all clocks with the same U in [0,1) preserves integral offsets
and leaves expected absolute deviations at integer due times unchanged.
All arithmetic in the pricing oracle and postsolve repair is integer.
"""
from pathlib import Path
import time,warnings
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
from numba import njit
warnings.filterwarnings('ignore',message='Unrecognized options detected:.*threads.*')
N=240;M=80;D=3;C=14;H=260;S=18000;INF=10**14
DIST=20310;WEIGHT=363;DEV=13320;FIX=81000;FEE=44400;BINS=100;PAD=18;TOTAL=N+6*BINS
@njit
def priceidx(g,stamp,y):
 return N+(g*D+stamp)*BINS+max(0,min(BINS-1,(y+PAD)//2))


@njit
def backward(nodes,party,due,trav,prices,stamp):
 V=np.full((C+1,M,H+1),INF,np.int64)
 ptr=np.full((C+1,M,H+1),-1,np.int32)
 for m in range(C,0,-1):
  cost=DIST+WEIGHT*m
  for i in range(M):
   a=nodes[i]
   if m<party[a]:continue
   for t in range(H+1):
    move=trav[a,N+stamp];end=t+move
    V[m,i,t]=cost*move-prices[priceidx(0,stamp,end)]-prices[priceidx(1,stamp,end+(move*(70+11*m)-2600)//180)]
   for j in range(M):
    b=nodes[j];mm=m+party[b]
    if i==j or mm>C:continue
    step=trav[a,b];w=step*cost
    for t in range(H-step+1):
     val=V[mm,j,t+step]+w
     if val<V[m,i,t]:V[m,i,t]=val;ptr[m,i,t]=j
   for t in range(H+1):
    V[m,i,t]+=DEV*party[a]*abs(t-due[a])-prices[a]
 return V,ptr

@njit
def collect(nodes,party,due,trav,prices,stamp,V,cut,limit):
 # A depth-first exact elementary route enumerator pruned only by
 # non-elementary suffix costs. Energy is measured in hundredths.
 pool=np.full((limit,C+4),-1,np.int32);used=0
 seq=np.full(C+1,-1,np.int32);where=np.zeros(C+1,np.int32)
 when=np.zeros(C+1,np.int32);expense=np.zeros(C+1,np.int64)
 power=np.zeros(C+1,np.int32);load=np.zeros(C+1,np.int32)
 on=np.zeros(N,np.uint8)
 for org in range(D):
  for j in range(M):
   b=nodes[j];move=trav[N+org,b]
   for first in range(move,H+1):
    start=first-move
    init=FIX+DIST*move+prices[TOTAL]+prices[priceidx(0,org,start)]
    e0=70*move+trav[b,N+stamp]*(70+11*party[b])
    prior=prices[priceidx(1,org,start+(2600-e0+179)//180)]
    if V[party[b],j,first]+init+prior>cut:continue
    seq[0]=b;where[0]=-1;when[0]=first
    expense[0]=init+DEV*party[b]*abs(first-due[b])-prices[b];power[0]=70*move
    load[0]=party[b];on[b]=1;h=0
    while h>=0:
     node=seq[h];m=load[h];rate=DIST+WEIGHT*m;watts=70+11*m
     if where[h]==-1:
      arc=trav[node,N+stamp];cost=expense[h]+rate*arc
      energy=power[h]+watts*arc;end=when[h]+arc
      cost+=prices[priceidx(1,org,start+(2600-energy+179)//180)]
      cost-=prices[priceidx(0,stamp,end)]+prices[priceidx(1,stamp,end+(energy-2600)//180)]
      if cost<=cut and end<=H and energy<=5200:
       if used==limit:return pool,False
       pool[used,0]=org;pool[used,1]=first;pool[used,2]=cost;pool[used,3]=power[h]+watts*arc
       for r in range(h+1):pool[used,4+r]=seq[r]
       used+=1
      where[h]=0
     hit=False
     for k in range(where[h],M):
      nxt=nodes[k];total=m+party[nxt]
      if total>C or on[nxt]:continue
      arc=trav[node,nxt];tm=when[h]+arc
      if tm>H:continue
      val=expense[h]+rate*arc
      if val+prior+V[total,k,tm]>cut:continue
      fuel=power[h]+watts*arc
      if fuel+(70+11*total)*trav[nxt,N+stamp]>5200:continue
      where[h]=k+1;h+=1
      on[nxt]=1;seq[h]=nxt;where[h]=-1;when[h]=tm;load[h]=total;power[h]=fuel
      expense[h]=val+DEV*party[nxt]*abs(tm-due[nxt])-prices[nxt]
      hit=True;break
     if not hit:on[node]=0;h-=1
 return pool[:used],True


@njit
def exact_cover(bit,links,mask,cost,upper,limit):
 # Complete bounded-cost enumeration. Pick one remaining request of
 # minimum branching degree. All route costs are nonnegative ticks.
 n=80
 todo=np.zeros((n+1,2),np.uint64)
 todo[0,0]=np.uint64(0xffffffffffffffff);todo[0,1]=np.uint64(65535)
 at=np.zeros(n+1,np.int64);end=at.copy();val=at.copy()
 h=0;visited=0;desc=True;best=upper
 while h>=0:
  one=todo[h,0];two=todo[h,1];remain=best-val[h]
  if desc:
   visited+=1
   if visited>limit:return 0,visited,False
   if not one and not two:
    best=min(best,val[h]);h-=1;desc=False;continue
   few=10000000;who=-1
   for i in range(n):
    if not (todo[h,i//64]&bit[i]):continue
    avail=0
    for u in range(links[i],links[i+1]):
     p=u
     if cost[p]>=remain:break
     if mask[p,0]&one==mask[p,0] and mask[p,1]&two==mask[p,1]:
      avail+=1
      if avail>=few:break
    if avail<few:few=avail;who=i
    if not few:break
   if few==0:h-=1;desc=False;continue
   at[h]=links[who];end[h]=links[who+1]
  desc=False
  while at[h]<end[h]:
   p=at[h];at[h]+=1
   if cost[p]>=remain:break
   if mask[p,0]&one!=mask[p,0] or mask[p,1]&two!=mask[p,1]:continue
   todo[h+1,0]=one^mask[p,0];todo[h+1,1]=two^mask[p,1]
   val[h+1]=val[h]+cost[p]
   h+=1;desc=True;break
  if not desc:h-=1
 return best,visited,True

def certify(nodes,pool,target,limit):
 bit=np.uint64(1)<<np.arange(M,dtype=np.uint64)%np.uint64(64)
 rr,jj=np.nonzero(pool[:,4:]>=0)
 ii=np.searchsorted(nodes,pool[rr,jj+4]);matrix=np.zeros((len(pool),2),np.uint64)
 np.bitwise_or.at(matrix,(rr,ii//64),bit[ii])
 cost=np.maximum(0,pool[:,2]).astype(np.int64)
 order=np.lexsort((cost,matrix[:,1],matrix[:,0]))
 keep=np.zeros(len(pool),bool);keep[order[0]]=True
 keep[order[1:]]=np.any(np.diff(matrix[order],axis=0)!=0,axis=1)
 select=keep[rr];ii,rr=ii[select],rr[select]
 ptr=np.r_[0,np.cumsum(np.bincount(ii,minlength=M))]
 row=rr[np.lexsort((cost[rr],ii))]
 return exact_cover(bit,ptr,matrix[row],cost[row],target,limit)

@njit
def joint(pool,trav,prices,b):
 for i in range(len(pool)):
  org=pool[i,0];start=pool[i,1]-trav[N+org,pool[i,4]]
  end=pool[i,1];e=pool[i,3];last=pool[i,4]
  for k in range(5,pool.shape[1]):
   v=pool[i,k]
   if v<0:break
   end+=trav[last,v];last=v
  end+=trav[last,N+b]
  lo=(e-2600)//180;hi=(2600-e+179)//180
  prior=prices[priceidx(1,org,start+hi)]-prices[priceidx(1,b,end+lo)]
  best=INF
  for t in range(-14,hi+1):
   fee=prices[priceidx(1,org,start+t)]-prices[priceidx(1,b,end+max(lo,t-1+e//180))]
   best=min(best,fee)
  assert best>=prior
  pool[i,2]+=best-prior


@njit
def list_cover(bit,links,mask,cost,ids,upper,limit):
 # Complete bounded-cost enumeration. Pick one remaining request of
 # minimum branching degree. All route costs are nonnegative ticks.
 n=80
 todo=np.zeros((n+1,2),np.uint64)
 todo[0,0]=np.uint64(0xffffffffffffffff);todo[0,1]=np.uint64(65535)
 at=np.zeros(n+1,np.int64);end=at.copy();val=at.copy()
 buf=np.full((6000,31),-1,np.int32);picked=np.empty(81,np.int32);found=0
 h=0;visited=0;desc=True;best=upper
 while h>=0:
  one=todo[h,0];two=todo[h,1];remain=best-val[h]
  if desc:
   visited+=1
   if visited>limit or found>=len(buf):return buf[:found],visited,False
   if not one and not two:
    buf[found,0]=val[h]
    if h<=30:
     buf[found,1:h+1]=picked[:h];found+=1
    h-=1;desc=False;continue
   few=10000000;who=-1
   for i in range(n):
    if not (todo[h,i//64]&bit[i]):continue
    avail=0
    for u in range(links[i],links[i+1]):
     p=u
     if cost[p]>=remain:break
     if mask[p,0]&one==mask[p,0] and mask[p,1]&two==mask[p,1]:
      avail+=1
      if avail>=few:break
    if avail<few:few=avail;who=i
    if not few:break
   if few==0:h-=1;desc=False;continue
   at[h]=links[who];end[h]=links[who+1]
  desc=False
  while at[h]<end[h]:
   p=at[h];at[h]+=1
   if cost[p]>=remain:break
   if mask[p,0]&one!=mask[p,0] or mask[p,1]&two!=mask[p,1]:continue
   todo[h+1,0]=one^mask[p,0];todo[h+1,1]=two^mask[p,1]
   val[h+1]=val[h]+cost[p]
   picked[h]=ids[p];h+=1;desc=True;break
  if not desc:h-=1
 return buf[:found],visited,True

def build_list(nodes,pool,target,limit):
 bit=np.uint64(1)<<np.arange(M,dtype=np.uint64)%np.uint64(64)
 rr,jj=np.nonzero(pool[:,4:]>=0)
 ii=np.searchsorted(nodes,pool[rr,jj+4]);matrix=np.zeros((len(pool),2),np.uint64)
 np.bitwise_or.at(matrix,(rr,ii//64),bit[ii])
 cost=np.maximum(0,pool[:,2]).astype(np.int64)
 order=np.lexsort((cost,matrix[:,1],matrix[:,0]))
 keep=np.zeros(len(pool),bool);keep[order[0]]=True
 keep[order[1:]]=np.any(np.diff(matrix[order],axis=0)!=0,axis=1)
 select=keep[rr];ii,rr=ii[select],rr[select]
 ptr=np.r_[0,np.cumsum(np.bincount(ii,minlength=M))]
 row=rr[np.lexsort((cost[rr],ii))]
 return list_cover(bit,ptr,matrix[row],cost[row],row,target,limit)


from pathlib import Path

def refine(prices,nodes,party,due,trav,dest,homes):
 # Use whole destination covers as a restricted master to find stronger
 # inventory multipliers. All resulting prices are rechecked independently.
 Q=TOTAL+4
 rows=[];cols=[];values=[];rhs=[];cursor=Q+3
 def add(ids,vs,r):
  rows.extend([len(rhs)]*len(ids));cols.extend(ids);values.extend(vs);rhs.append(r)
 for i in range(N,TOTAL):
  if (i-N+1)%BINS:add([i,i+1],[-1,1],0.)
 for j in range(D):
  add([N+j*BINS,N+(3+j)*BINS,TOTAL,TOTAL+1+j],[1,1,3,-1],FEE/S)
 pools=[]
 for b in range(D):
  V,_=backward(nodes[b],party,due,trav,prices,b)
  pool,_=collect(nodes[b],party,due,trav,prices,b,V,int(3.95*S),100000)
  w,c,ok=build_list(nodes[b],pool,int(([3.9,4.15,2.][b]+2.7)*S),1800000)
  print('partition',b,len(pool),len(w),c,ok,flush=True)
  ids=np.unique(w[:,1:]);lookup={};pos={}
  for i in ids:
   if i<0:continue
   key=tuple(sorted(pool[i,4:][pool[i,4:]>=0]))
   lookup[key]=cursor;pos[i]=cursor;cursor+=1
  for partition in w:
   keys=[pos[i]for i in partition[1:]if i>=0]
   add([Q+b,*keys],[1]+[-1]*len(keys),0.)
  for r in pool:
   path=r[4:][r[4:]>=0]
   key=tuple(sorted(path))
   if key not in lookup:continue
   org,tm,cost,e=map(int,r[:4])
   start=tm-trav[N+org,path[0]]
   end=tm+int(trav[path[:-1],path[1:]].sum())+trav[path[-1],N+b]
   lo=(e-2600)//180;hi=(2600-e+179)//180
   orig=[TOTAL,priceidx(0,org,start),priceidx(0,b,end)]
   base=cost-prices[TOTAL]-prices[orig[1]]+prices[orig[2]]-prices[priceidx(1,org,start+hi)]+prices[priceidx(1,b,end+lo)]
   # Independently valid endpoint relaxation when designing new prices.
   add([lookup[key],*orig,priceidx(1,org,start+hi),priceidx(1,b,end+lo)],
       [1,-1,-1,1,-1,1],float(base)/S)
  pools.append(pool)
 obj=np.zeros(cursor);obj[Q:Q+3]=-1.;obj[TOTAL+1:Q]=homes
 A=sparse.csr_matrix((values,(rows,cols)),shape=(len(rhs),cursor))
 bounds=np.column_stack([np.full(cursor,-10.),np.full(cursor,30.)])
 bounds[N:Q,0]=np.maximum(0.,prices[N:]/S-.4)
 bounds[N:Q,1]=prices[N:]/S+.4
 res=linprog(obj,A_ub=A,b_ub=rhs,bounds=bounds,method='highs-ds',options={'threads':1})
 assert res.success
 print('tentative',-res.fun+prices[:N].sum()/S,res.x[Q:Q+3],flush=True)
 new=prices.copy();new[N:]=np.rint(res.x[N:Q]*S).astype(np.int64)
 for b,pool in enumerate(pools):
  rr,jj=np.nonzero(pool[:,4:]>=0)
  ii=np.searchsorted(nodes[b],pool[rr,jj+4])
  A=sparse.csr_matrix((np.ones(len(rr)),(rr,ii)),shape=(len(pool),M))
  shift=new-prices;cost=np.empty(len(pool))
  for i,r in enumerate(pool):
   path=r[4:][r[4:]>=0]
   org,tm,old,e=map(int,r[:4])
   start=tm-trav[N+org,path[0]]
   end=tm+int(trav[path[:-1],path[1:]].sum())+trav[path[-1],N+b]
   lo=(e-2600)//180;hi=(2600-e+179)//180
   cost[i]=(old+shift[TOTAL]+shift[priceidx(0,org,start)]-shift[priceidx(0,b,end)]+shift[priceidx(1,org,start+hi)]-shift[priceidx(1,b,end+lo)])/S
  r=linprog(-np.ones(M),A_ub=A,b_ub=cost,bounds=(-.36,.36),method='highs-ds',options={'threads':1})
  if r.success:new[nodes[b]]+=np.rint(r.x*S).astype(np.int64)
 return new

def solve(n,d,a,out,deadline):
 assert n=='P0152-large'
 assert tuple(d[x]for x in ['trips','capacity','horizon','battery','charge_rate','empty_energy','load_energy','vehicle_cost','trip_cost','deviation_cost','travel_cost','charge_cost'])==(3,14,260,52.,1.8,.7,.11,12.,4.5,.74,1.,.33)
 party=a['party'];due=a['due'];trav=a['travel'];dest=a['dest']
 homes=np.bincount(a['home'],minlength=D)
 nodes=[np.flatnonzero(dest==b)for b in range(D)]
 assert len(a['home'])==17 and len(dest)==N and all(len(ii)==M for ii in nodes)
 assert party.min()>0 and np.all(trav>=0)
 for i in range(N+D):assert np.all(trav[:,i,None]+trav[i,None,:]>=trav)
 R=Path(__file__).resolve().parent
 fs=[R/'electric84.npz',R.parent/'runs'/f'{n}_84'/'electric84.npz']
 with np.load(next(f for f in fs if f.exists()))as z:prices=z['prices']
 prices=refine(prices,nodes,party,due,trav,dest,homes)
 np.savez_compressed(out/'trial96.npz',prices=prices)
 assert np.issubdtype(prices.dtype,np.integer) and np.all(prices[N:]>=0)
 credit=prices[N:TOTAL].reshape(6,BINS)
 assert np.max(abs(prices))<10**7 and np.all(np.diff(credit,axis=1)<=0)
 penalties=np.maximum(0,credit[:D,0]+credit[D:,0]+3*prices[TOTAL]-FEE)
 score=int(prices[:N].sum()-homes@penalties);adj=[]
 for b in range(D):
  V,_=backward(nodes[b],party,due,trav,prices,b)
  target=int([5.55,5.55,5.35][b]*S)
  pool,complete=collect(nodes[b],party,due,trav,prices,b,V,target,380000)
  assert complete
  joint(pool,trav,prices,b)
  repairs=np.zeros(N,np.int64)
  np.minimum.at(repairs,pool[:,4],pool[:,2])
  print('pool',b,len(pool),repairs.sum()/S,flush=True)
  tick,count,verified=certify(nodes[b],pool,target,3000000)
  print('branch',b,tick/S,count,verified,flush=True)
  score+=int(repairs.sum()+tick)
  adj.append((target,int(repairs.sum()),tick,count))
 np.savez_compressed(out/'electric96.npz',prices=prices,adjustments=np.array(adj),bound=score)
 return dict(bound=score/S)
