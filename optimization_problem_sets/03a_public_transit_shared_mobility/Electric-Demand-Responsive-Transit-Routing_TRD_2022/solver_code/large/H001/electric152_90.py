"""Electric 240-request simultaneous time, activation and load-energy pricing.
One distance unit with q passengers costs 1+(11/60)*(.7+.11*q).
If a trip is followed by another at the same depot, e+e'<=52+1.8*gap.
Use two inventories of available vehicles by time, before and after
transforming vehicle ready times with this two-trip energy inequality.
Rounding all clocks with the same U in [0,1) preserves integral offsets
and leaves expected absolute deviations at integer due times unchanged.
All arithmetic in the pricing oracle and postsolve repair is integer.
"""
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


from pathlib import Path

@njit
def exact_cover(bit,links,mask,cost,ids,upper,limit):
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
 return exact_cover(bit,ptr,matrix[row],cost[row],row,target,limit)


from pathlib import Path
from scipy.optimize import milp,LinearConstraint,Bounds
from pathlib import Path


@njit
def damage(dev,i,x):
 z=x//180;rem=x-180*z
 return dev[i,z]+(dev[i,z+1]-dev[i,z])*(rem/180.)

@njit
def blocks(home,first,last,earliest,dur,energy,dev,mass,extra,margin,slack):
 n=len(last);limit=400000
 output=np.empty((limit,10),np.float64);cnt=0
 for i in range(n):
  for dep in range(D):
   e1=energy[i,dep]
   if e1>5200:continue
   l1=first[i,dep]
   start=max(earliest[i],l1)
   v1=dev[i,start]+l1+dur[i]+16.5
   if cnt>=limit-10:return output[:cnt]
   output[cnt,0]=dep;output[cnt,1]=i;output[cnt,2]=-1;output[cnt,3]=-1;output[cnt,4]=start;output[cnt,5:9]=0.;output[cnt,9]=v1;cnt+=1
   for j in range(i+1,n):
    e2=energy[j,last[i]]
    if e2>5200:continue
    l2=first[j,last[i]]
    b12=(dur[i]+l2)*180+max(0,e1+e2-5200)
    if earliest[i]+b12/180>earliest[j]+2*margin:continue
    y0=max(earliest[i]-margin,l1)*180;y1=(earliest[i]+margin)*180
    z0=(earliest[j]-margin)*180;z1=(earliest[j]+margin)*180
    base=l1+dur[i]+l2+dur[j]+21.
    best=1.e9
    if cnt>=limit-10:return output[:cnt]
    for yy in range(y0,y1+1,180):
     for mode in range(2):
      y=yy if not mode else min(yy,earliest[j]*180-b12)
      if y<y0:continue
      z=max(earliest[j]*180,y+b12)
      if z>z1:continue
      gap=z-y-(dur[i]+l2)*180
      charge=e1-min(e1,5200-e2,max(180,e1-gap))
      val=base+damage(dev,i,y)+damage(dev,j,z)+.33*charge/180
      if val<best:
       best=val;output[cnt,0]=dep;output[cnt,1]=i;output[cnt,2]=j;output[cnt,3]=-1;output[cnt,4]=y/180.;output[cnt,5]=z/180.;output[cnt,6]=0.;output[cnt,7]=charge;output[cnt,8]=0.;output[cnt,9]=val
    if best<1.e9:cnt+=1
    else:continue
    for k in range(j+1,n):
     if cnt>=limit-10:return output[:cnt]
     l3=first[k,last[j]];e3=energy[k,last[j]]
     if e3>5200:continue
     fixed=base+l3+dur[k]+4.5
     floor=fixed+dev[i,start]+dev[j,earliest[j]]+dev[k,earliest[k]]+.33*max(0,e1+e2+e3-5200)/180
     cutoff=slack+mass[i]+mass[j]+mass[k]-extra[dep]
     if floor>cutoff:continue
     b23=(dur[j]+l3)*180+max(0,e2+e3-5200)
     b13=(dur[i]+l2+dur[j]+l3)*180+e1+e2+e3-5200
     u0=earliest[k]*180;u1=u0+margin*180
     if max(y0+b12,z0)+b23>u1 or y0+b13>u1:continue
     best=1.e9
     for yy in range(y0,y1+1,180):
      for zz in range(z0,z1+1,180):
       for mode in range(3):
        if mode==0:y=yy;z=max(zz,y+b12)
        elif mode==1:z=zz;y=min(yy,z-b12)
        else:z=min(zz,u0-b23);y=min(yy,z-b12,u0-b13)
        if y<y0 or z<z0 or z>z1:continue
        u=max(u0,z+b23,y+b13)
        if u>u1:continue
        gap1=z-y-(dur[i]+l2)*180;gap2=u-z-(dur[j]+l3)*180
        d1=min(e1,5200-e2,max(180,e1-gap1),5200+gap2-e2-e3)
        charge1=e1-d1
        d2=min(e2+d1,5200-e3,max(180,e2+d1-gap2))
        charge2=e2+d1-d2
        if charge1>gap1 or charge2>gap2:continue
        val=fixed+damage(dev,i,y)+damage(dev,j,z)+damage(dev,k,u)+.33*(charge1+charge2)/180
        if val<best:
         best=val;output[cnt,0]=dep;output[cnt,1]=i;output[cnt,2]=j;output[cnt,3]=k;output[cnt,4]=y/180.;output[cnt,5]=z/180.;output[cnt,6]=u/180.;output[cnt,7]=charge1;output[cnt,8]=charge2;output[cnt,9]=val
     if best<1.e9:cnt+=1
 return output[:cnt]

def assign(a,paths,dual,margin=9,seconds=12.,slack=7.):
 trav=a['travel'];party=a['party'];dest=a['dest'];due=a['due']
 home=a['home'];cnt=len(paths)
 starts=[];last=[];early=[];duration=[];energy=[];dev=[]
 for seq in paths:
  v=dest[seq[0]]
  q=np.r_[seq,N+v];legs=trav[q[:-1],q[1:]]
  cum=np.r_[0,np.cumsum(legs)]
  preferred=due[seq]-cum[:-1]
  mass=party[seq]
  median=int(np.sort(np.repeat(preferred,mass))[(mass.sum()-1)//2])
  first=trav[N:,seq[0]]
  early.append(max(0,median));starts.append(first);last.append(v);duration.append(cum[-1])
  energy.append(70*first+legs@(70+11*np.cumsum(mass)))
  dev.append(.74*(np.abs(preferred[:,None]-np.arange(H+1)) * mass[:,None]).sum(axis=0))
 ix=np.argsort(early)
 paths=[paths[i]for i in ix]
 data=[np.asarray(x)[ix]for x in (starts,last,early,duration,energy,dev)]
 prices=dual[:N]/S
 mass=np.r_[np.array([prices[path].sum()for path in paths]),0.]
 coeff=dual[N:TOTAL].reshape(6,BINS)
 extra=np.maximum(0,coeff[:D,0]+coeff[D:,0]+3*dual[TOTAL]-FEE)/S
 arcs=blocks(home,*data,mass,extra,margin,slack)
 seqs=arcs[:,1:4].astype(int)
 adjust=arcs[:,9]-mass[seqs].sum(axis=1)+extra[arcs[:,0].astype(int)]
 conflict=np.zeros((cnt+1,cnt+1),bool)
 for p in range(cnt):
  for j in range(p+1,cnt):
   if set(paths[p])&set(paths[j]):conflict[p,j]=True
 keep=(adjust<=slack)
 for i,j in [(0,1),(0,2),(1,2)]:keep&=~conflict[seqs[:,i],seqs[:,j]]
 arcs=arcs[keep];w=arcs[:,9];ncol=len(w)
 print('chain reduced',cnt,len(keep),ncol,flush=True)
 seqs=arcs[:,1:4].astype(int)
 cols,offset=np.where(seqs>=0)
 A=sparse.csc_matrix((np.ones(len(cols)+ncol),(np.r_[seqs[cols,offset],cnt+arcs[:,0].astype(int)],np.r_[cols,np.arange(ncol)])),shape=(cnt+3,ncol))
 members=np.concatenate(paths);idx=np.repeat(np.arange(cnt),list(map(len,paths)))
 T=sparse.csc_matrix((np.ones(len(members)),(members,idx)),shape=(N,cnt))
 matrix=sparse.bmat([[A[:cnt],-sparse.eye(cnt)],[A[cnt:],None],[None,T]],format='csc')
 rows=LinearConstraint(matrix,np.r_[np.zeros(cnt+D),np.ones(N)],np.r_[np.zeros(cnt),np.bincount(home),np.ones(N)])
 res=milp(np.r_[w,np.zeros(cnt)],integrality=np.r_[np.ones(ncol),np.zeros(cnt)],bounds=Bounds(0,1),constraints=rows,
     options={'threads':1,'time_limit':seconds,'mip_rel_gap':.0005})
 print('chain',len(paths),ncol,res.fun,flush=True)
 if res.x is None:return None
 routes=np.full((len(home),3,N),-1,np.int32);begin=np.zeros((len(home),3));charge=begin.copy()
 free=[list(np.flatnonzero(home==b))for b in range(D)]
 for col in np.flatnonzero(res.x[:ncol]>.5):
  rec=arcs[col];org=int(rec[0]);idx=free[org].pop();ready=0.
  for j in range(3):
   p=int(rec[j+1])
   if p<0:begin[idx,j]=ready;continue
   seq=paths[p];routes[idx,j,:len(seq)]=seq
   begin[idx,j]=rec[j+4]-data[0][p,org]
   if j<2:charge[idx,j]=rec[j+7]/180
   ready=rec[j+4]+data[3][p]+charge[idx,j];org=data[1][p]
 return dict(routes=routes,start=begin,charge=charge)


def solve(n,d,a,out,deadline):
 import electric152 as api
 R=Path(__file__).resolve().parent
 fs=[R/'electric84.npz',R.parent/'runs'/f'{n}_84'/'electric84.npz']
 with np.load(next(f for f in fs if f.exists()))as z:prices=z['prices']
 party=a['party'];due=a['due'];trav=a['travel'];dest=a['dest']
 sets=[]
 for b in range(D):
  nodes=np.flatnonzero(dest==b)
  V,_=backward(nodes,party,due,trav,prices,b)
  pool,allfound=collect(nodes,party,due,trav,prices,b,V,int(3.8*S),100000)
  w,c,ok=certify(nodes,pool,int(([3.9,4.15,2.][b]+2.4)*S),2000000)
  print('partition',b,len(pool),len(w),c,ok,flush=True)
  sets.append((pool,w))
 valbest=1.e8;best=None
 for lim,margin,slack,secs in [(.75,5,6.,20),(1.,5,6.,35),(1.35,5,6.,55),(1.6,5,6.,90),(1.8,5,6.,120)]:
  if time.time()>deadline-10:break
  paths=[]
  for pool,w in sets:
   ids=np.unique(w[w[:,0]<=w[:,0].min()+int(lim*S),1:])
   for i in ids:
    if i<0:continue
    p=pool[i,4:];paths.append(p[p>=0].copy())
  if len(paths)>245:continue
  sol=assign(a,paths,prices,margin,min(deadline-time.time()-5,secs),slack)
  if sol is None:continue
  v=api.verify(d,a,sol);assert v['passed'],v
  if v['objective']<valbest:
   valbest=v['objective'];best=sol
   print('verified',v,flush=True)
   np.savez_compressed(out/'electric90.npz',**best)
 assert best is not None
 return dict(solution=best)
