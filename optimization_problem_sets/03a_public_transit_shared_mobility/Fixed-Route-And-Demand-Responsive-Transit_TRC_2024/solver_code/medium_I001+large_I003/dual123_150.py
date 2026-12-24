"""P0123 optional-stop certificate for terminal demand.
All costs below are in eighths. Baseline: one module per leg and direct
riding time. For each nominal train and scenario enumerate exactly the
subsets of its own catchable groups; track the load crossing each 20-seat
threshold to the terminal. Removed catchable groups can only take earlier
DRT because assignment is to the earliest service. Each such DRT must be
before the next same-origin arrival. Charge one full vehicle to that group.
For each missed group charge the minimum of next-train wait plus mandatory
ride stops, waiting to the next same-origin arrival, and one DRT fare.
If no next train stops at that origin, a later one cannot beat the second
price (24-14>3). Use a cap of 48 minutes less prefix skips on the final
cohort. On a DRT carrying multiple groups every group except the latest has
already waited to the next same-origin arrival. Thus no trip is charged
twice. Relax non-nominal loads, inventory timing and headway. The adjacent-pattern
costs add. Minimize them by a shortest path including a terminal train.
For nonnegative station prices P with P_0=P_21=0 and P_u-P_{u-1}<=14,
add the final net module depletion minus initial stock times P to cost.
This is nonpositive. On each rail leg the adjusted surcharge per module
is 14+P_u-P_{u+1} >= 0 and telescopes from the crossing station k to
14(21-k)+P_k. Baseline unit charges telescope as well. Passenger DRT
terminates at 21, and empty DRT costs at least 14 per module-leg even
if it takes all available price gain. Thus dropping them is safe.
Scenario probabilities are rational decimals, multiplied by 10^18
and split into two base-10^9 digits. No floating point rounding is used
in either the relaxation or the dynamic program. At most 120 trains,
54 scenarios and 8 origins, all partial costs under 10^4 per train:
the digit sums and weighted costs stay below the int64 limit.
"""
import numpy as np
from numba import njit
from fractions import Fraction as F
from pathlib import Path
import hashlib,json,math

@njit
def local(sz,arr,wt,lag,extra,capacity,K):
 W,U=sz.shape;H=len(lag);v=np.zeros((H,W),np.int64)
 load=np.empty(1<<U,np.int64);cost=np.empty(1<<U,np.int64)
 for a in range(H):
  for w in range(W):
   load[0]=0;cost[0]=0;n=1
   for k in range(U):
    if lag[a,k]<arr[w,k]:continue
    legs=20-k;m=sz[w,k];charge=2*(lag[a,k]-arr[w,k]+extra[a,k])*m
    j=n
    for idx in range(n):
     cur=load[idx];post=cur+m
     if post<=capacity:
      inc=max((post-1)//20,0)-max((cur-1)//20,0)
      load[j]=post;cost[j]=cost[idx]+charge+inc*(14*legs+K[w,k])
      j+=1
     cost[idx]+=36*legs+K[w,k]
    n=j
   best=cost[0]
   for z in range(1,n):best=min(best,cost[z])
   v[a,w]=best
 return v
@njit
def transit(base,inc,lag,index):
 H=len(lag);U=lag.shape[1];v=np.empty((H,2),np.int64);back=np.empty(H,np.int64)
 order=np.argsort(base[:,0])
 for b in range(H):
  hi=2**61;lo=2**61;first=-1
  for a in order:
   x=base[a,0];y=base[a,1]
   if x>hi:break
   for k in range(U):
    c=inc[k,min(3,max(0,lag[a,k])),index[b,k]]
    x+=c[0];y+=c[1]
   x+=y//10**9;y%=10**9
   if x<hi or x==hi and y<lo:
    hi=x;lo=y;first=a
  v[b,0]=hi;v[b,1]=lo;back[b]=first
 return v,back

def prove(data):
 allstop=False
 d=data['completed_model'];n=len(d['dwells']);scen=d['scenarios'];W=len(scen)
 assert d['stations']==22 and d['baseline_arrivals']==list(range(1,n*24,24))
 assert d['shift_bounds']==[[0,5]]*n and d['capacity']==20 and d['running_time']==5 and d['dwells']==[2]*n
 assert (d['value_time'],d['zeta_pa'],d['zeta_op'],d['wait_weight'],d['ride_weight'])==(.25,.5,1.,2,1)
 U=max(p['origin']for s in scen for p in s['passengers']);assert 1<=U<=8
 sz=np.zeros((n-1,W,U),np.int64);arr=sz.copy()
 scale=10**18
 ws=[F(str(s['probability']))*scale for s in scen]
 assert min(ws)>0 and abs(sum(ws)-scale)<1000 and all(q.denominator==1 for q in ws)
 assert n==120 and W==54
 wt=np.array([divmod(int(q),10**9)for q in ws],np.int64)
 for w,s in enumerate(scen):
  for p in s['passengers']:
   u=p['origin'];i,l=divmod(p['arrival']-3-7*u,24)
   assert p['destination']==21 and 1<=u<=U and 1<=l<=3 and 0<=i<n-1 and sz[i,w,u-1]==0
   sz[i,w,u-1]=p['size'];arr[i,w,u-1]=l
 assert 1<=sz.min() and sz.max()<=13
 legs=20-np.arange(U);stops=np.array([[(j>>k)&1 for k in range(U)]for j in range(1<<U)for x in range(6)])
 delta=np.arange(len(stops))%6
 if allstop:stops=stops[-6:];delta=delta[-6:]
 lag=delta[:,None]-2*np.cumsum(1-stops,axis=1)
 extra=stops.sum(1)[:,None]-np.cumsum(stops,axis=1)+(20-U if allstop else 0)
 lag=np.where(stops==1,lag,-100)
 adj=np.where(stops==1,lag+extra,40)
 index=adj+16
 assert index.min()>=0 and index.max()<=56
 fixed=(5*(sz*legs).sum((0,2))+756*n)@wt
 K=prices(d)
 fixed-=(K@np.array(d['initial_units'][1:U+1]))@wt
 assert np.all(K>=0)and np.all(np.diff(K,axis=1,prepend=0)<=14)
 values=np.zeros((len(lag),2),np.int64);path=[]
 for i in range(n-1):
  base=values+local(sz[i],arr[i],wt,lag,extra,20*d['max_formation'],K)@wt
  inc=np.zeros((U,4,57,2),np.int64)
  for k in range(U):
   later=24+arr[i+1,:,k] if i+1<n-1 else np.full(W,48-2*k)
   cap=np.minimum(24+np.arange(-16,41)[:,None],later)
   expense=np.minimum(36*legs[k]+K[:,k],2*(cap-arr[i,:,k])*sz[i,:,k])
   assert expense.min()>=0
   for h in range(2):
    inc[k,:,:,h]=((arr[i,:,k][None,:]>np.arange(4)[:,None])*wt[:,h])@expense.T
  values,back=transit(base,inc,lag,index);path.append(back)
  assert values.min()>=0 and values.max()<2**61
 j=min(range(len(values)),key=lambda i:tuple(values[i]))
 x,y=fixed+values[j];v=F(int(x)*10**9+int(y),8*scale)
 trace=[j]
 for b in path[::-1]:trace.append(int(b[trace[-1]]))
 return dict(exact=str(v),prices=K.tolist(),patterns=trace[::-1],scope='allstop'if allstop else 'optional',count=len(lag))
import json
def prices(d):
 U=8;W=len(d['scenarios'])
 lam=np.zeros((W,U),np.int64)
 for w,s in enumerate(d['scenarios']):
  M=len(d['dwells']); sz=np.zeros((M,U),np.int64)
  for p in s['passengers']:
   u=p['origin'];i=(p['arrival']-3-7*u)//24;sz[i,u-1]=p['size']
  load=sz.cumsum(axis=1);inc=np.diff(np.maximum((load+19)//20,1),axis=1,prepend=1).sum(axis=0)
  I=d['initial_units'][1:9];pending=0
  for u in range(7,-1,-1):
   pending+=inc[u]
   if pending>=I[u]:lam[w,u]=14
   pending=max(0,pending-I[u])
  for u in range(1,8):
   if lam[w,u]:lam[w,u]+=lam[w,u-1]
 return lam
