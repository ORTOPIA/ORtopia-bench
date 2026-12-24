"""Single-instance neighborhood search for P0030-large."""
import gc
import math
import time
import numpy as np
import distribution30 as mod


def propagate(A,b,op,l,u,integer):
 # For each target column remove its own minimal contribution. Handles rows
 # where ALL minima are finite as well as rows with one open minimum.
 M,N=A.shape
 for iteration in range(7):
  changed=0
  for sg in (1,-1):
   for i in range(0,M,45000):
    j=min(M,i+45000);p=A.indptr[i:j+1];a0=p[0];a1=p[-1];ix=A.indices[a0:a1]
    v=A.data[a0:a1]*sg;cnt=np.diff(p)
    ids=np.repeat(np.arange(j-i,dtype='i4'),cnt)
    amin=np.where(v>0,l[ix],u[ix])*v
    inf=np.isneginf(amin);amin[inf]=0.
    num=np.bincount(ids,inf,minlength=j-i)
    act=op[i:j]!=(b'>' if sg>0 else b'<')
    act&=(num<=1)&(cnt<50000)
    mask=(num[ids]==inf)&act[ids]
    if not mask.any():continue
    sabs=np.bincount(ids,np.abs(amin),minlength=j-i)
    rem=b[i:j]*sg-np.bincount(ids,amin,minlength=j-i)
    rem+=1.e-9*(1+np.abs(b[i:j])+sabs)
    val=(rem[ids[mask]]+amin[mask])/v[mask];k=ix[mask];pos=v[mask]>0
    ints=integer[k]
    val[ints&pos]=np.floor(val[ints&pos]);val[ints&~pos]=np.ceil(val[ints&~pos])
    test=pos&(val<u[k]);changed+=test.sum();np.minimum.at(u,k[test],val[test])
    test=(~pos)&(val>l[k]);changed+=test.sum();np.maximum.at(l,k[test],val[test])
  assert np.all(l<=u)
  if not changed:break

def poly(g,q,l,u):
 x=np.where(q>0,np.clip(-g/np.where(q>0,2*q,1),l,u),np.where(g<0,u,l))
 x=np.where((q==0)&(g==0),0,x)
 v=(g+q*x)*x
 mask=q<0
 if mask.any():
  L=l[mask];U=u[mask];gl=g[mask];ql=q[mask]
  v[mask]=np.minimum((gl+ql*L)*L,(gl+ql*U)*U)
 return v


def encode(d,a,s,read,N):
 t=mod.stages(d,a);f=np.zeros((t['T'],t['B']));rec=np.zeros((t['S'],t['T'],t['V']))
 f[:,0]=s['setup'];f[:,t['z']]=s['visit'];f[:,t['x']]=s['arc']
 rec[:,:,0]=s['production']
 for k,j in [('inventory','inv'),('shortage','shortage'),('delivery','q')]:rec[:,:,t[j]]=s[k]
 for day,b in enumerate(s['arc']):
  for truck,u in enumerate(b):
   following=dict(zip(t['src'][u],t['dst'][u]));cur=following.get(0,0)
   for k in range(len(following)):
    if not cur:break
    f[day,t['rank'][truck,cur-1]]=k;cur=following.get(cur,0)
 return np.r_[f.ravel(),rec.ravel()]


def solve(d,a,deadline,starts=(),multipliers=()):
 """Use instance metadata and arrays, with an absolute time.time() deadline.

 Supply optional same-instance warm starts as decision dictionaries or
 primal vectors and optional initial row multipliers in dual sign convention.
 """
 z={}
 sgn=1
 attempt=405
 rng=np.random.default_rng(30+23000+attempt)
 def accept(sol,raw=None):
  v=mod.verify(d,a,sol)
  if not v.get('passed') or not np.isfinite(v['objective']):return False
  val=float(v['objective'])
  if raw is not None and abs(val-raw)>max(1e-5,abs(val)*1e-8):return False
  if 'objective' in z and sgn*val>=sgn*z['objective']:return False
  z.update(objective=val,solution=sol)
  return True
 def bound(v):
  if not np.isfinite(float(v)) or ('bound'in z and sgn*float(v)<=sgn*float(z['bound'])):return False
  z.update(bound=v)
  return True
 m,cb,reader=mod.build(None,d,a)
 assert cb is None
 gc.collect()
 A=m.A;A.sum_duplicates();A.eliminate_zeros();A.sort_indices()
 M,N=A.shape
 assert m.maximize==(sgn==-1)
 c=m.c*sgn;b=m.b;B=float(m.ObjCon)*sgn
 l=np.zeros(N)if m.lb is None else np.broadcast_to(np.asarray(m.lb,float),(N,)).copy()
 u=np.full(N,np.inf)if m.ub is None else np.broadcast_to(np.asarray(m.ub,float),(N,)).copy()
 l[l<=-1e20]=-np.inf;u[u>=1e20]=np.inf
 binary=m.typ==b'B';u[binary]=np.minimum(u[binary],1.);l[binary]=np.maximum(l[binary],0.)
 assert set(np.unique(m.typ))<={b'B',b'I',b'C'} and (l<=u).all()
 integer=m.typ!=b'C'
 Q=np.zeros(N)
 if m.qobj is not None:
  coef,(i,j)=m.qobj;assert np.array_equal(i,j)
  np.add.at(Q,i,sgn*coef)
 assert np.min(Q)>=0
 le=m.op==b'<';ge=m.op==b'>'
 assert ((m.op==b'=')|le|ge).all()
 propagate(A,b,m.op,l,u,integer)
 AT=A.T
 def check(x):
  if x.shape!=(N,) or reader is None or not np.isfinite(x).all():return False
  if np.any(x>u+1e-6)or np.any(x<l-1e-6)or np.any(np.abs(x[integer]-np.rint(x[integer]))>1.e-6):return False
  err=A@x-b
  if np.max(np.where(le,err,np.where(ge,-err,abs(err))))>1.e-5:return False
  try:
   raw=sgn*(B+(c+Q*x)@x)
   if 'objective'in z and sgn*(raw-z['objective'])>=-1e-7:return False
   return accept(reader(x),raw)
  except Exception:return False
 seed=None;seedscore=float('inf')
 for start in starts:
  try:
   if isinstance(start,dict):
    try:accept(start)
    except Exception:pass
    sol=encode(d,a,start,reader,N)
   else:
    sol=np.array(start,dtype=float,copy=True).ravel()
   if sol.size!=N:continue
   if not np.isfinite(sol).all():continue
   sol[integer]=np.rint(sol[integer])
   cst=B+(c+Q*sol)@sol
   if cst>=seedscore-1.e-8:continue
   violation=A@sol-b
   worst=max(float((sol-u).max()),float((l-sol).max()),float(np.where(le,violation,np.where(ge,-violation,abs(violation))).max()))
   if worst>2.1e-5:
    continue
   restored=reader(sol)
   v=mod.verify(d,a,restored)
   if not v['passed'] or abs(sgn*v['objective']-cst)>max(1.e-5,1.e-8*abs(cst)):continue
   # Equality with the registered objective is necessary for many warm starts.
   # It is not an improvement and must not replace a better accepted solution.
   accept(restored,cst*sgn)
   seedscore=cst;seed=sol
  except Exception:continue
 AA=abs(A)
 row=np.asarray(AA.sum(axis=1)).ravel();col=np.asarray(AA.sum(axis=0)).ravel()
 counts=np.bincount(A.indices,minlength=N)
 assert max(counts)<1e8
 finite=np.isfinite(l)&np.isfinite(u)
 def certify(y,step):
  if time.time()>deadline-8:return
  assert np.all(y[le]>=0)and np.all(y[ge]<=0)
  g=c+AT@y
  mag=abs(c)+AA.T@abs(y);err=(counts+5)*5.e-15*mag
  if not finite.all():
   # Zero terms with zero magnitude are exactly zero. No use of artificial finite caps.
   if ((g-err<0)&np.isposinf(u)).any() or ((g+err>0)&np.isneginf(l)).any():return
  phi=poly(g,Q,l,u).sum()
  lm=np.where(np.isfinite(l),abs(l),0.);um=np.where(np.isfinite(u),abs(u),0.)
  span=np.maximum(lm,um)
  if np.any((Q>0)&~finite):return
  # Finite-side endpoint bounds and a forward error allowance for floating summation.
  safety=abs(B)+1+abs(b)@abs(y)+(mag+Q*span)@span
  val=B+phi-b@y-(err@span+1e-10*safety)
  if not math.isfinite(val)or ('bound'in z and val<=sgn*z['bound']):return
  if 'objective'in z and val>sgn*z['objective']:raise ArithmeticError('recheck prices')
  bound(sgn*val)
 def patch(x,g,it):
  from scipy.optimize import milp,Bounds,LinearConstraint
  if Q.any() or reader is None:return x
  # Move toward cheap unused alternatives and follow conflicts through
  # occupied columns, instead of fixing every currently unused resource.
  if time.time()>deadline-12:return x
  incumbent=x>l+1.e-7
  active=np.flatnonzero(incumbent&(l<u))
  if len(active)==0:return x
  num=min(len(active),[10,25,50,100,200,500][it%6])
  if it%7 in (0,1,2):
   # Variables most in conflict with the relaxation, expanding from
   # a shared constraint before filling scattered alternatives.
   target=gapx-x
   movable=(u>l)&np.isfinite(target)
   distance=np.minimum(1.,abs(target))
   wgt=distance*(.2+np.maximum(0.,-g*np.sign(target)))*rng.uniform(.25,1.25,N)
   wgt[~movable]=-1.
   leader=wgt.argmax()
   incident=Ac[:,leader].indices
   incident=incident[(degrees[incident]>1)&(degrees[incident]<12000)]
   if len(incident):
    nbr=np.unique(A[incident].indices)
    nbr=nbr[movable[nbr]]
   else:nbr=np.empty(0,dtype=int)
   pick=nbr[np.argsort(-wgt[nbr])[:num]] if len(nbr) else np.argpartition(-wgt,num-1)[:num]
  elif it%4==0:
   weight=g[active]*np.abs(x[active])*rng.uniform(.65,1.35,len(active))
   pick=active[np.argpartition(weight,-num)[-num:]]
  elif it%4==1:
   weight=np.where(np.isfinite(u),gapx-x,0.)
   score=g*np.sign(weight)*np.minimum(np.abs(weight),50)
   score[(u<=l) | (abs(weight)<1.e-6)]=np.inf
   pick=np.argpartition(score,num-1)[:num]
  elif it%4==2:
   i=rng.integers(len(active)-num+1);pick=active[i:i+num]
  else:pick=rng.choice(active,size=num,replace=False)
  free=pick
  budget=[6000,16500,28000,40000,8900][(it+attempt)%5]
  for hop in range(3+it%3):
   idx=np.unique(Ac[:,free].indices)
   if not len(idx) or len(idx)>115000:break
   deg=degrees[idx];idx=idx[(deg>=2)&(deg<=(3500 if hop==0 else 210))]
   if not len(idx):break
   if degrees[idx].sum()>1600000:idx=rng.choice(idx,min(350,len(idx)),replace=False)
   alt=np.unique(A[idx].indices);alt=alt[u[alt]>l[alt]]
   if not len(alt):break
   if len(alt)>budget:
    weight=((x[alt]-gapx[alt])*g[alt])/(1.+np.abs(g[alt]))+.1*rng.random(len(alt))+.2*incumbent[alt]
    alt=alt[np.argpartition(weight,-budget)[-budget:]]
   free=np.union1d(alt,free)
   if len(free)>=budget:break
  if len(free)<2:return x
  sub=Ac[:,free];idx=np.unique(sub.indices)
  if len(idx)>180000 or sub.nnz>1500000:return x
  rowmat=sub[idx,:];rhs=b[idx]-(A@x)[idx]+rowmat@x[free]
  if not np.any(c[free]):return x
  cons=LinearConstraint(rowmat,np.where(le[idx],-np.inf,rhs),np.where(ge[idx],np.inf,rhs))
  cap=min(deadline-time.time()-44,[19.,45.,80.,105.][it%4])
  if cap<1:return x
  ans=milp(c[free],integrality=integer[free],bounds=Bounds(l[free],u[free]),constraints=cons,options={'time_limit':cap,'threads':1,'node_limit':5600,'mip_rel_gap':.000005})
  if ans.x is None or c[free]@(x[free]-ans.x)<1.e-7:return x
  trial=x.copy();trial[free]=ans.x;trial[integer]=np.rint(trial[integer])
  if check(trial):
   return trial
  return x
 # Reprice supplied multipliers on the full matrix.
 y=np.zeros(M)
 best_y=None;strong=-np.inf
 for f0 in (None,*multipliers):
  if f0 is not None:
   yy=np.asarray(f0,dtype=float)
   if len(yy)<M or not np.isfinite(yy).all():continue
   yy=yy[:M]
   y=yy.copy()
  y[le]=np.maximum(0,y[le]);y[ge]=np.minimum(0,y[ge])
  certify(y,-1)
  if 'bound'in z and sgn*z['bound']>strong:
   best_y=y.copy();strong=sgn*z['bound']
 if best_y is not None:y=best_y
 else:y=np.zeros(M)
 # Coordinate maximization on disjoint unit assignments. For every row,
 # use the other multipliers to locate a breakpoint. Certify afterwards
 # using the original residuals, even with missing groups or ties.
 degrees=np.diff(A.indptr)
 groups=np.empty(0,dtype=int)
 subset=np.where((b==1)&(~le)&(~ge)&(degrees>1)&(degrees<=1500))[0]
 if len(subset)and not Q.any():
  t=A[subset];v=t.indices
  valid=(t.data==1)&(l[v]==0)&(u[v]>=1)&np.isfinite(u[v])
  good=np.minimum.reduceat(valid,t.indptr[:-1]);subset=subset[good]
  if len(subset):
   # select rows whose support is disjoint in this pass
   tmp=A[subset];first=np.full(N,len(subset),dtype='i4')
   np.minimum.at(first,tmp.indices,np.repeat(np.arange(len(subset)),np.diff(tmp.indptr)))
   groups=subset[np.minimum.reduceat(first[tmp.indices],tmp.indptr[:-1])==np.arange(len(subset))]
   del first,tmp
  del t,v,valid
 cut=A[groups]
 def fixdual(mult):
  if not len(groups):return mult
  new=mult.copy();new[groups]=0.;g=c+AT@new
  new[groups]=-np.minimum.reduceat(g[cut.indices],cut.indptr[:-1])
  return new
 if len(groups):
  y=fixdual(y);certify(y,-2)
 Ac=A.tocsc() if seed is not None or reader is not None else None
 x=seed.copy() if seed is not None else np.clip(np.zeros(N),l,u)
 # Ruiz balancing avoids suppressing rows with a few very large coefficients.
 D=np.ones(N);H=np.ones(M)
 for _ in range(3):
  H=1/np.sqrt(np.maximum(1e-14,AA@D*H))*H
  D=1/np.sqrt(np.maximum(1e-14,AA.T@H*D))*D
 scale=max(.0001,min(5000,float(np.median(abs(c[c!=0]))) if np.any(c)else 1.))
 sx=.91*D/np.maximum(1e-9,AA.T@H);sy=.91*H/np.maximum(1.e-9,AA@D)
 avg=y.copy();k=0;patchid=0;last=time.time();nextdual=last+40
 while time.time()<deadline:
  if k%85==0:
   ratio=scale*[.018,.088,.5,3.,16.][(k//85+attempt)%5]*rng.uniform(.6,1.7)
   tx=sx/ratio;ty=sy*ratio;den=1+2*Q*tx
   if k:y=.54*y+.46*avg
  if time.time()>deadline-56:break
  k+=1
  x0=x;x=np.clip((x-tx*(c+AT@y))/den,l,u)
  y+=ty*(A@(2*x-x0)-b)
  y[le]=np.maximum(0,y[le]);y[ge]=np.minimum(0,y[ge])
  avg+=(y-avg)/min(k,100)
  if k in (2,20) or k%85==0 or time.time()>nextdual:
   certify(fixdual(avg),k);certify(fixdual(y),k)
   if len(groups) and k%170==0:y=fixdual(y)
   nextdual=time.time()+65
   if seed is None and reader is not None and not Q.any():
    trial=x.copy();trial[integer]=np.rint(trial[integer])
    if check(trial):seed=trial
  if seed is not None and not Q.any() and (k==1 or k%11==0 or time.time()-last>28):
   gapx=x
   seed=patch(seed,c+AT@avg,patchid);patchid+=1;last=time.time()
 return z.get('solution')
