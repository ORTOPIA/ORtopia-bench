from util import *
from numba import njit
import junction190 as m
pid='P0190';d,a=load(pid);X=a['distance'].astype('i4');H=a['home'].astype('i4');h=a['headway'].astype('i4')
move,gaps=m.geometry(d,a);G=len(h)
assert X.max()<300 and H.shape==(65536,16) and h.min()>=14 and h.max()<=22
# Prove unavoidable stages and barrier minima with mandatory-vehicle lane counts
L=np.zeros((4,2),dtype=np.int32)+80
for app in range(4):
 for lane in (0,1):
  if app<2 and lane==0:continue
  mi=((H[app::4]==lane)&~move[app::4]).sum(1)
  L[app,lane]=max(80,int(((mi-1)*h[app::4]).max()))
A=max(int(sum(L[0])),int(sum(L[1])));B=max(int(sum(L[2])),int(sum(L[3])))
budget=16384*8
@njit
def prepare(row,move,gaps,H):
 labels=np.zeros(34,np.int64)
 for k in range(16):
  if move[row,k]:labels[gaps[row,k]]|=1<<k
 masks=np.empty(65536,np.int64);masks[0]=0;cnt=1
 for t in labels:
  if t==0:continue
  fresh=cnt
  for k in range(16):
   if t&(1<<k):
    for r in range(cnt):masks[fresh+r]=masks[r]|(1<<k)
    fresh+=cnt
  cnt=fresh
 return masks[:cnt]
@njit
def later(X,H,h,move,gaps,L):
 # For t>=234 all lane clocks at position j>=1 exceed free time as free times increase by <=17.
 # For first-position anomalies use sorted distance test: if >=234 on a first lane car, retain a lower bound only.
 # For each pattern only lane count and switch penalties matter; compressed distribution by min switch for that count.
 agg=np.zeros((2,577,577),np.int64)
 for row in range(len(h)):
  app=row%4
  if app<2:continue
  hh=h[row]
  masks=prepare(row,move,gaps,H)
  cost=np.full(17,100000,np.int64)
  for z in masks:
   cnt=0;pen=0
   for j in range(16):
    sw=(z>>j)&1
    pen+=sw*8;cnt+=H[row,j]^sw
   cost[cnt]=min(cost[cnt],pen)
  for s in range(L[app,0],289):
   prior=0;best=100000
   for cnt in range(17):
    if cost[cnt]>=100000 or (15-cnt)*hh>s:continue
    value=cost[cnt]+cnt*s+hh*((16-cnt)*(15-cnt)+cnt*(cnt-1))//2
    if value>=best:continue
    prior=max(L[app,1],(cnt-1)*hh)+s
    if prior<=s+288:agg[app-2,s,prior]+=value-best
    best=value
    if cnt>0:break
   agg[app-2,s,0]+=100000
 return agg
@njit
def early(X,H,h,move,gaps,L,knots,tmin,tmax,Smin,Smax):
 # Evaluate each pattern by the two FIFO earliest-arrival formulas.
 # For every integer first interval s, group only by minimum barrier required.
 # Aggregate optimized rows over barriers at the specified full-cycle knots.
 nk=len(knots);A=np.zeros((2,nk,289,tmax+1),np.int64)
 for row in range(len(h)):
  app=row%4
  if app>=2:continue
  hh=h[row];masks=prepare(row,move,gaps,H)
  best=np.full((289,tmax+1,nk),100000,np.int32)
  free=np.empty(16,np.int32);green=np.empty(16,np.int32);red=np.empty(16,np.int32)
  for z in masks:
   g=0;r=0;sw=0;last0=0;last1=0
   for k in range(16):
    change=(z>>k)&1;sw+=change
    if H[row,k]^change:
     last1=max(X[row,k],last1)
     red[r]=last1-r*hh;last1+=hh;r+=1
    else:
     last0=max(X[row,k],last0)
     green[g]=last0;last0+=hh;g+=1
   # Red arrivals are j*h+max(red[j],s). red[j] nondecreasing.
   # Green arrivals until s-8; subsequent ones roll to the next cycle.
   ma=max(tmin,last1-hh);sep=max(L[app,1],(r-1)*hh)
   if sep>288 or ma>tmax:continue
   fee=sw*8+(r*(r-1)+g*(g-1))*hh//2
   for i in range(r):fee+=red[i]
   rc=0;gc=0
   for s in range(Smin,min(Smax,tmax-sep)+1):
    while rc<r and red[rc]<=s:
     fee+=s-red[rc];rc+=1
    while gc<g and green[gc]<=s-8:
     fee+=green[gc]-(g-1-gc)*hh;gc+=1
    start=max(ma,s+sep)
    for ix in range(nk):
     value=fee+(g-gc)*knots[ix]
     if value<best[s,start,ix]:best[s,start,ix]=value
    fee+=rc
  for s in range(Smin,Smax+1):
   for ix in range(nk):
    v=100000
    for t in range(tmin,tmax+1):
     v=min(v,best[s,t,ix])
     A[app,ix,s,t]+=v
 return A
if __name__=='__main__':
 print(L,A,B,flush=True)
 t0=time.time();laterX=later(X,H,h,move,gaps,L).cumsum(axis=2)
 np.save('later190.npy',laterX);print('late',time.time()-t0,flush=True)
 knots=np.array([A+B,630,700,1152])
 earlyX=early(X,H,h,move,gaps,L,knots,A,500,80,288)
 print('early',time.time()-t0,flush=True)
 np.savez_compressed('early190.npz',knots=knots,A=earlyX)
