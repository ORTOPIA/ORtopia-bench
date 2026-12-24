"""P0497 whole-calendar destroy/reinsert with exact time-window and risk replay."""
from pathlib import Path
import numpy as np,time
from numba import njit
from math import comb
BAD=1.e15
N=184;K=8;T=5;B=187;W=194

@njit
def cost(row,L,h,plan,meta):
 if L==0:return 0.
 tau,distance,window,svc,detour,limit,capacity,qty,uncertain,access,risk,fixed,dur=meta
 k=h//T;t=h%T
 latest=520;v=B
 for j in range(L-1,-2,-1):
  u=row[j]if j>=0 else B
  latest=min(window[u,1],latest-svc[u]-tau[h,u,v])
  if latest<window[u,0]:return BAD
  v=u
 tm=latest;u=B;load=0;count=0;sigma=0;extra=0.;bill=float(fixed[k])
 a=0;b=0;c=0
 for j in range(L+1):
  v=row[j]if j<L else B
  tm=max(window[v,0],tm+svc[u]+tau[h,u,v])
  if tm>window[v,1]or tm-latest>limit[h]:return BAD
  bill+=distance[h,u,v]
  if v<N:
   if not access[k,v]:return BAD
   z=plan[v];load+=qty[z,t];sigma+=uncertain[z,t]
   if load>capacity[k]:return BAD
   count+=1;extra+=detour[h,v]
  else:
   if v<B and u>=N:return BAD
   if v==N:a+=1
   elif v==N+1:b+=1
   elif v==N+2:c+=1
   elif load:return BAD
   if max(a,b,c)>2:return BAD
   if count:bill+=extra/count*risk[k,load,sigma]
   count=0;load=0;sigma=0;extra=0.
  u=v
 return bill+dur[k]*(tm-latest)

@njit
def remove_node(row,L,idx):
 for i in range(idx,L-1):row[i]=row[i+1]
 L-=1
 if idx<L and row[idx]>=N and (idx==0 or row[idx-1]>=N):
  for j in range(idx,L-1):row[j]=row[j+1]
  L-=1
 return L

@njit
def insertion(buf,L,j,node):
 for i in range(L,j,-1):buf[i]=buf[i-1]
 buf[j]=node

@njit
def reroute(paths,lens,plan,oldvals,stock,active,pool,meta,seed,iters,temp):
 np.random.seed(seed)
 H=K*T;fee=oldvals.copy()
 total=fee.sum()+stock[plan].sum();best=total
 P=paths.copy();L=lens.copy();A=plan.copy()
 sa=np.empty(W,np.int32);sb=np.empty(W,np.int32)
 trial=np.empty((T,W),np.int32);trialL=np.empty(T,np.int32);trialF=np.empty(T)
 idx=np.empty(T,np.int32);slot=np.empty(T,np.int32)
 for turn in range(iters):
  rate=temp*(1.-turn/iters)**2+.001
  op=np.random.randint(30)
  if op<3:
   # Change one complete bin policy. Retained collections may change their amounts.
   u=np.random.randint(N);prev=plan[u]
   z=pool[u,np.random.randint(pool.shape[1])]
   if prev==z:continue
   plan[u]=z;diff=stock[z]-stock[prev];valid=True
   for t in range(T):
    idx[t]=-1
    if not active[prev,t]:continue
    for k in range(K):
     h=k*T+t
     for v in range(lens[h]):
      if paths[h,v]==u:idx[t]=h;slot[t]=v;break
     if idx[t]>=0:break
    assert idx[t]>=0
    h=idx[t];trial[t]=paths[h];m=lens[h]
    if not active[z,t]:m=remove_node(trial[t],m,slot[t])
    trialL[t]=m;trialF[t]=cost(trial[t],m,h,plan,meta)
    diff+=trialF[t]-fee[h]
    if trialF[t]>BAD/2:valid=False;break
   if valid:
    for t in range(T):
     if active[prev,t] or not active[z,t]:continue
     least=BAD
     for k in range(K):
      h=k*T+t;m=lens[h]
      if not meta[9][k,u]:continue
      for j in range(m+1):
       sa[:m]=paths[h,:m];insertion(sa,m,j,u)
       if j<m:
        cur=cost(sa,m+1,h,plan,meta)
        if cur-fee[h]<least:
         least=cur-fee[h];trialF[t]=cur;trialL[t]=m+1;trial[t]=sa;idx[t]=h
       if not m or j==m:
        for d in range(N,B):
         sa[j+1]=d
         cur=cost(sa,m+2,h,plan,meta)
         if cur-fee[h]<least:
          least=cur-fee[h];trialF[t]=cur;trialL[t]=m+2;trial[t]=sa;idx[t]=h
     if least>BAD/2:valid=False;break
     diff+=least
   if valid and (diff<0 or np.random.random()<np.exp(-diff/rate)):
    for t in range(T):
     h=idx[t]
     if h<0:continue
     paths[h]=trial[t];lens[h]=trialL[t];fee[h]=trialF[t]
    total+=diff
   else:plan[u]=prev
  else:
   h=np.random.randint(H)
   if not lens[h]:continue
   t=h%T;g=np.random.randint(K)*T+t
   if np.random.random()<.48:g=h
   a=lens[h];b=lens[g];sa[:a]=paths[h,:a]
   if h!=g:sb[:b]=paths[g,:b]
   ia=np.random.randint(a)
   if op<7:
    # Adjust the unloading site or position, insert or remove a discharge.
    g=h
    if op==3:
     if ia<1:continue
     insertion(sa,a,ia,np.random.randint(N,B));a+=1
    elif op==4:
     if sa[ia]<N:continue
     a=remove_node(sa,a,ia)
    elif op==5:
     if sa[ia]<N:continue
     sa[ia]=np.random.randint(N,B)
    else:
     if ia==0:continue
     sa[ia],sa[ia-1]=sa[ia-1],sa[ia]
   elif op<13:
    g=h;ib=np.random.randint(a)
    if ia>ib:ia,ib=ib,ia
    if ia==ib:continue
    for j in range((ib-ia+1)//2):
     sa[ia+j],sa[ib-j]=sa[ib-j],sa[ia+j]
   elif op<19:
    if not b:continue
    ib=np.random.randint(b)
    if h==g:sa[ia],sa[ib]=sa[ib],sa[ia]
    else:sa[ia],sb[ib]=sb[ib],sa[ia]
   elif op<26:
    u=sa[ia]
    if u>=N:continue
    if h==g:
     for j in range(ia,a-1):sa[j]=sa[j+1]
     insertion(sa,a-1,np.random.randint(a),u)
    else:
     a=remove_node(sa,a,ia)
     j=np.random.randint(max(1,b))
     insertion(sb,b,j,u);b+=1
     if b==1:sb[1]=np.random.randint(N,B);b=2
   else:
    if h==g:continue
    ib=np.random.randint(b+1)
    if op==26:ia=0;ib=0
    if op==27:
     while ia and sa[ia-1]<N:ia-=1
     while ib and sb[ib-1]<N:ib-=1
    if ia+b-ib>W or ib+a-ia>W:continue
    sa[ia:ia+b-ib]=paths[g,ib:b];sb[ib:ib+a-ia]=paths[h,ia:a]
    a,b=ia+b-ib,ib+a-ia
   c1=cost(sa,a,h,plan,meta);diff=c1-fee[h]
   if c1>BAD/2:continue
   c2=0.
   if g!=h:
    c2=cost(sb,b,g,plan,meta)
    if c2>BAD/2:continue
    diff+=c2-fee[g]
   if diff<0 or np.random.random()<np.exp(-diff/rate):
    total+=diff;paths[h,:a]=sa[:a];lens[h]=a;fee[h]=c1
    if h!=g:paths[g,:b]=sb[:b];lens[g]=b;fee[g]=c2
  if total<best-1e-7:
   best=total;P[:]=paths;L[:]=lens;A[:]=plan
 return P,L,A,best


@njit
def place_one(u,P,L,A,fee,starts,stock,active,meta):
 # Compute the best insertion for every calendar at once. A synthetic
 # zero-load visit gives all day-specific timings. Only the risk term and
 # the capacity of the touched segment depend on the selected calendar.
 lo=starts[u];hi=starts[u+1];M=hi-lo
 best=np.full((T,M),BAD)
 vehicle=np.full((T,M),-1,np.int32);pos=vehicle.copy();dump=vehicle.copy()
 delta=np.empty((T,M))
 buf=np.empty(W,np.int32)
 tau,dist,win,svc,det,shift,cap,qt,er,access,risk,fixed,dur=meta
 A[u]=len(qt)-1
 for h in range(K*T):
  k=h//T;t=h%T
  if not access[k,u]:continue
  m=L[h];j=0
  for r in range(m+1):
   if r<m and P[h,r]<N:continue
   if r==m and j<m:break
   charge=BAD;where=-1;site=-1
   q=0;e=0;factor=det[h,u]*1.
   for a in range(j,r):
    v=P[h,a];q+=qt[A[v],t];e+=er[A[v],t];factor+=det[h,v]
   factor/=1+r-j
   if r<m:
    for a in range(j,r+1):
     buf[:m]=P[h,:m];insertion(buf,m,a,u)
     z=cost(buf,m+1,h,A,meta)
     if z<charge:charge=z;where=a
   else:
    buf[:m]=P[h,:m];buf[m]=u
    for d in range(N,B):
     buf[m+1]=d;z=cost(buf,m+2,h,A,meta)
     if z<charge:charge=z;where=m;site=d
   j=r+1
   if charge>BAD*.5:continue
   base=charge-fee[h]-factor*risk[k,q,e]
   for p in range(M):
    i=lo+p
    if not active[i,t] or q+qt[i,t]>cap[k]:continue
    value=base+factor*risk[k,q+qt[i,t],e+er[i,t]]
    if value<best[t,p]:
     best[t,p]=value;vehicle[t,p]=h;pos[t,p]=where;dump[t,p]=site
 value=BAD;pick=-1
 for p in range(M):
  trial=stock[lo+p]
  for t in range(T):
   if active[lo+p,t]:trial+=best[t,p]
  if trial<value:value=trial;pick=p
 if value>BAD*.5:return False
 A[u]=lo+pick
 for t in range(T):
  if not active[lo+pick,t]:continue
  h=vehicle[t,pick];a=pos[t,pick]
  insertion(P[h],L[h],a,u);L[h]+=1
  if dump[t,pick]>=0:
   P[h,L[h]]=dump[t,pick];L[h]+=1
  fee[h]=cost(P[h],L[h],h,A,meta)
  if fee[h]>BAD*.5:return False
 return True

@njit
def improve(paths,lens,plan,oldvals,starts,stock,active,meta,seed,iters,temp):
 np.random.seed(seed)
 H=K*T;fee=oldvals.copy();total=fee.sum()+stock[plan].sum();best=total
 opt=paths.copy();cnt=lens.copy();act=plan.copy()
 for turn in range(iters):
  P=paths.copy();L=lens.copy();A=plan.copy();F=fee.copy()
  root=np.random.randint(N)
  if turn<N:root=turn
  group=np.empty(24,np.int32);group[0]=root;marked=np.zeros(N,np.bool_);marked[root]=True
  size=1
  if turn>=N:
   m=np.random.randint(2,10)
   if np.random.random()<.3:
    # perturb an entire unloading segment or a short stretch
    h=np.random.randint(H)
    if L[h]==0:continue
    j=np.random.randint(L[h])
    while j>0 and P[h,j-1]<N:j-=1
    for i in range(j,L[h]):
     v=P[h,i]
     if v>=N or size>=m:break
     if not marked[v]:group[size]=v;size+=1;marked[v]=True
   else:
    while size<m:
     ref=group[np.random.randint(size)]
     score=1.e9;sel=-1
     for v in range(N):
      if marked[v]:continue
      dist=meta[1][0,ref,v]*(.5+np.random.random())
      if dist<score:score=dist;sel=v
     group[size]=sel;marked[sel]=True;size+=1
   np.random.shuffle(group[:size])
  valid=True
  for h in range(H):
   dirty=False
   for j in range(L[h]-1,-1,-1):
    v=P[h,j]
    if v<N and marked[v]:L[h]=remove_node(P[h],L[h],j);dirty=True
   if dirty:
    F[h]=cost(P[h],L[h],h,A,meta)
    if F[h]>BAD*.5:valid=False;break
  if not valid:continue
  for j in range(size):
   if not place_one(group[j],P,L,A,F,starts,stock,active,meta):valid=False;break
  if not valid:continue
  val=F.sum()+stock[A].sum();rate=temp*(1.-turn/iters)**2+.001
  if val<=total+1e-8 or (turn>=N and np.random.random()<np.exp((total-val)/rate)):
   total=val;fee=F;paths=P;lens=L;plan=A
   if val<best-1e-7:
    best=val;opt=paths.copy();cnt=lens.copy();act=plan.copy()
 return opt,cnt,act,best

def solve(n,d,a,out,deadline):
 import waste497 as api
 assert n=='P0497-large' and d['bins']==N and d['periods']==T and d['trucks']==K
 opts=api.patterns(d,a)
 parts=[r for rows in opts for r in rows]
 starts=np.r_[0,np.cumsum(list(map(len,opts)))]
 target=np.array([r[0]for r in parts],np.int8)
 qty=np.array([r[1]for r in parts],np.int16);unc=np.array([r[2]for r in parts],np.int16)
 stock=np.array([r[3]for r in parts]);active=target>0
 rng=np.random.default_rng(49766);pool=np.empty((N,64),np.int32)
 for u in range(N):
  j=np.arange(starts[u],starts[u+1]);approx=stock[j]+33*active[j].sum(axis=1)+.65*qty[j].sum(axis=1)
  order=j[np.argsort(approx)];pool[u,:]=rng.choice(order,size=64,replace=True)
  for k in range(48):pool[u,k]=order[k%min(18,len(order))]
 graphs=[api.routing(d,a,k,t)for k in range(K)for t in range(T)]
 nodes=np.r_[np.arange(N),184,186,188,190]
 tau=np.stack([r[1][nodes][:,nodes]for r in graphs])
 distance=np.stack([r[0][nodes][:,nodes]*a['distance_rate'][h//T]for h,r in enumerate(graphs)])
 detour=np.stack([r[4]for r in graphs])
 svc=graphs[0][2][nodes];win=graphs[0][3][nodes]
 risk=np.zeros((K,81,4*N+1))
 from scipy.special import bdtrc
 u=np.arange(81)[:,None];err=np.arange(1,4*N+1)[None,:]
 for k in range(K):
  cut=(a['vehicle_capacity'][k]-u+2*err)//4
  risk[k,:,1:]=.75*np.where(cut>=err,0.,np.where(cut<0,1.,bdtrc(cut,err,0.5)))
 qty=np.vstack([qty,np.zeros((1,T),np.int16)])
 unc=np.vstack([unc,np.zeros((1,T),np.int16)])
 meta=(tau,distance,win,svc,detour,a['shift'].ravel(),a['vehicle_capacity'],qty,unc,a['accessible'],risk,a['fixed'],a['duration_rate'])
 def decode(z):
  assert api.verify(d,a,z)['passed']
  A=np.array([next(j for j in range(starts[i],starts[i+1])if np.array_equal(target[j],row))for i,row in enumerate(z['target'])],np.int32)
  P=np.zeros((K*T,W),np.int32);L=np.zeros(K*T,np.int32)
  for h in range(K*T):
   row=z['stops'][z['stops'][:,0]==h,1][1:-1].astype(int)
   L[h]=len(row);P[h,:len(row)]=np.where(row<N,row,N+(row-N)//2)
  return P,L,A
 def encode(P,L,A):
  rows=[]
  for h in range(K*T):
   if L[h]==0:continue
   route=[190];count=[0,0,0]
   for j in P[h,:L[h]]:
    if j<N:route.append(j)
    else:route.append(N+2*(j-N)+count[j-N]);count[j-N]+=1
   route.append(191)
   dist,tau1,svc1,win1,_=graphs[h]
   t=520
   for i,j in zip(route[-2::-1],route[:0:-1]):
    t=min(win1[i,1],t-tau1[i,j]-svc1[i])
   rows.append((h,190,t))
   for i,j in zip(route,route[1:]):
    t=max(win1[j,0],t+tau1[i,j]+svc1[i]);rows.append((h,j,t))
  sol=dict(target=target[A].copy(),stops=np.array(rows,int))
  v=api.verify(d,a,sol);assert v['passed'],v
  return sol,v
 R=Path(__file__).resolve().parent
 files=[R/'inputs31'/n/'risk66.npz']+list((R.parent/'runs').glob(n+'_*/risk66.npz'))+[R/'inputs31'/n/'history.npz']+list((R.parent/'runs').glob(n+'_*/budget-checkpoint.npz'))+list((R.parent/'runs').glob(n+'_*/solution.npz'))
 best=BAD
 for f in files:
  if not f.exists():continue
  try:
   with np.load(f,allow_pickle=False)as z:P,L,A=decode(z)
   sol,chk=encode(P,L,A)
   if chk['objective']<best:best=chk['objective'];state=P,L,A;res=sol
  except (AssertionError,IndexError,KeyError,ValueError):continue
 assert best<BAD
 print('baseline',best,flush=True)
 update=0
 offset=int(__import__("os").environ["OR_ATTEMPT"])*8019
 for it in range(300):
  if time.time()>deadline-10 or it-update>130:break
  P,L,A=[x.copy()for x in state]
  fee=np.array([cost(P[h],L[h],h,A,meta)for h in range(K*T)])
  assert abs(fee.sum()+stock[A].sum()-best)<1.e-5
  temp=[5.,9.,4.,2.,1.5,6.,2.,.75][it%8]
  if it%4 in (0,2):
   trial=improve(P,L,A,fee,starts,stock,active,meta,706942+it+offset,2400,1.6*temp)
  else:
   trial=reroute(P,L,A,fee,stock,active,pool,meta,703219+it+offset,780000,temp)
  if trial[-1]<best-1.e-6:
   sol,ver=encode(*trial[:3]);assert abs(ver['objective']-trial[-1])<1.e-5
   best=ver['objective'];state=trial[:3];res=sol;update=it
   np.savez_compressed(out/'risk70.npz',**sol)
   print('verified',it,ver,flush=True)
 return dict(solution=res)
