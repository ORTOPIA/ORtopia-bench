"""Single-instance dual pricing for P0215-large."""
import gc
import math
import time
import inspect
import numpy as np
import scipy.sparse as sp
import mine215 as mod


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
 e=inspect.getclosurevars(read).nonlocals
 return np.r_[np.eye(e['J'])[s['plan']].ravel(),s['tons_shipped'],s['deviation'].ravel()]


def solve(d,a,deadline,starts=(),multipliers=()):
 """Use instance metadata and arrays, with an absolute time.time() deadline.

 Supply optional same-instance warm starts as decision dictionaries or
 primal vectors and optional initial row multipliers in dual sign convention.
 """
 z={}
 sgn=1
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
 # Reprice supplied multipliers on the full matrix.
 y=np.zeros(M)
 best_y=None;strong=-np.inf
 for f0 in (None,*multipliers):
  if f0 is not None:
   yy=np.asarray(f0,dtype=float)
   if yy.shape!=(M,) or not np.isfinite(yy).all():continue
   y=yy.copy()
  y[le]=np.maximum(0,y[le]);y[ge]=np.minimum(0,y[ge])
  certify(y,-1)
  if 'bound'in z and sgn*z['bound']>strong:
   best_y=y.copy();strong=sgn*z['bound']
 if best_y is not None:y=best_y
 else:y=np.zeros(M)
 # Rounding the residual knapsack after eliminating each continuous
 # contribution at its most favorable bound. Sum floor((k+1)*w_i/D)*z_i<=k
 # for nonnegative integral z_i and D strictly larger than the capacity.
 # Use both signs of equalities. No restriction on other variables.
 origM=M
 blocks=[];bounds=[];added=0
 for k0 in (1,3,7):
  for sg in (1.,-1.):
   budget=32000
   for i0 in range(0,origM,32768):
    if budget<=0:break
    end=min(origM,i0+32768);p=A.indptr[i0:end+1];length=np.diff(p)
    if p[-1]==p[0]:continue
    rr=np.repeat(np.arange(end-i0),length)
    vv=A.data[p[0]:p[-1]]*sg;idx=A.indices[p[0]:p[-1]]
    low=np.where(vv>0,l[idx],u[idx])*vv
    right=b[i0:end]*sg
    rem=right-np.bincount(rr,low,minlength=end-i0)
    pad=2.e-8*(1.+abs(right)+np.bincount(rr,abs(low),minlength=end-i0))
    ok=(m.op[i0:end]!=(b'>'if sg==1 else b'<'))&np.isfinite(rem)&(rem>pad)&(length>=2)
    # A binary literal is x or 1-x.
    kk=np.flatnonzero(ok[rr]&binary[idx]&(u[idx]==1.)&(l[idx]==0.))
    if not len(kk):continue
    ww=np.minimum(k0+1,np.floor((k0+1.)*abs(vv[kk])/(rem[rr[kk]]+pad[rr[kk]])))
    keep=ww>0;ww=ww[keep];kk=kk[keep]
    if not len(kk):continue
    nr=np.bincount(rr[kk],minlength=end-i0)
    # Ignore rows which are already exactly that cardinality constraint.
    real=np.bincount(rr[kk],np.maximum(0.,ww-k0*abs(vv[kk])/rem[rr[kk]]),minlength=end-i0)
    take=(nr>=2)&(real>1.e-6)&(np.bincount(rr[kk],ww,minlength=end-i0)>k0)
    if not take.any():continue
    take&=np.cumsum(take)<=budget
    active=take[rr[kk]];kk=kk[active]
    data=ww[active]*np.sign(vv[kk]);slots=np.r_[0,np.cumsum(nr[take])]
    cover=sp.csr_matrix((data,idx[kk],slots),shape=(int(take.sum()),N))
    rhs0=k0+np.add.reduceat(np.maximum(0.,-data),slots[:-1])
    if seed is not None:assert (cover@seed<=rhs0+1.e-5).all()
    blocks.append(cover);bounds.append(rhs0);budget-=len(rhs0)
 if blocks:
  A=sp.vstack([A]+blocks,format='csr')
  b=np.concatenate([b]+bounds)
  M=len(b);y=np.r_[y,np.zeros(M-origM)]
  le=np.r_[le,np.ones(M-origM,dtype=bool)]
  ge=np.r_[ge,np.zeros(M-origM,dtype=bool)]
  AA=abs(A);AT=A.T;counts=np.bincount(A.indices,minlength=N)
 del blocks,bounds,m
 gc.collect()
 certify(y,-5)
 if Q.any():
  # Tangents of a convex separable objective only affect price proposals.
  anchor=seed if seed is not None else np.clip(np.zeros(N),l,u)
  cost=c+2*Q*anchor
 else:cost=c
 import highspy as hp
 hi=hp.Highs()
 lp=hp.HighsLp();lp.num_col_=N;lp.num_row_=M
 lp.col_cost_=cost;lp.col_lower_=l;lp.col_upper_=u
 lp.row_lower_=np.where(le,-np.inf,b);lp.row_upper_=np.where(ge,np.inf,b)
 lp.a_matrix_.format_=hp.MatrixFormat.kRowwise
 lp.a_matrix_.start_=A.indptr;lp.a_matrix_.index_=A.indices;lp.a_matrix_.value_=A.data
 for key,opt in [('threads',1),('output_flag',False),('solver','pdlp'),('presolve','off'),('pdlp_optimality_tolerance',1.e-7)]:
  assert hi.setOptionValue(key,opt)==hp.HighsStatus.kOk,key
 assert hi.passModel(lp)!=hp.HighsStatus.kError
 del lp
 def best():return sgn*z.get('bound',-sgn*np.inf)
 def price(yy,k):
  # Project all signs before certifying. For columns with an infinite
  # upper bound, a negative reduced cost invalidates the certificate.
  yy[le]=np.maximum(0.,yy[le]);yy[ge]=np.minimum(0.,yy[ge])
  if not np.isfinite(yy).all():return
  if not finite.all():
   missing=~finite
   for t in range(5):
    rr=c+AT@yy
    neg=(rr<1.e-10)&np.isposinf(u)
    pos=(rr>-1.e-10)&np.isneginf(l)
    invalid=neg|pos
    if not invalid.any():break
    lost=A[:,invalid].tocsc()
    v=rr[invalid];vv=lost.data
    targ=np.where(neg[invalid],1.e-8,-1.e-8)-v
    ids=lost.indices;col_id=np.repeat(np.arange(len(v)),np.diff(lost.indptr))
    delta=targ[col_id]/vv
    allowed=~((le[ids]&(yy[ids]+delta<0))|(ge[ids]&(yy[ids]+delta>0)))
    keys=np.full(len(v),len(ids))
    np.minimum.at(keys,col_id[allowed],np.flatnonzero(allowed))
    keys=keys[keys<len(ids)]
    if not len(keys):break
    np.add.at(yy,ids[keys],delta[keys])
    yy[le]=np.maximum(0.,yy[le]);yy[ge]=np.minimum(0.,yy[ge])
  certify(yy,k)
  return yy
 # Two scales, with a checkpoint before starting the longer pass.
 for epoch,limit in enumerate([345,3150]):
  left=deadline-time.time()-100
  if left<110:break
  hi.clearSolver()
  hi.setOptionValue('pdlp_scaling_mode',epoch)
  hi.setOptionValue('time_limit',float(min(limit,left)))
  stat=hi.run()
  ret=hi.getSolution()
  proposal=-np.array(ret.row_dual)
  if proposal.shape!=(M,):continue
  upper=best()
  trial=price(proposal,epoch*100)
  if trial is None:continue
  coeff=1. if best()>upper else 0.
  for k,alpha in enumerate([.5,.85,.97,.15,.025,.0025]):
   prev=best()
   certify(alpha*trial+(1-alpha)*y,epoch*100+k+1)
   if best()>prev:coeff=alpha
  if coeff:y=coeff*trial+(1.-coeff)*y
  if ret.value_valid and reader is not None:
   candidate=np.asarray(ret.col_value)
   if candidate.shape==(N,):
    candidate[integer]=np.rint(candidate[integer])
    check(candidate)
  if hi.getModelStatus()==hp.HighsModelStatus.kOptimal and epoch==0 and coeff>0 and best()>-np.inf:break
  if 'objective'in z and abs(sgn*z['objective']-best())<=1.e-8:break
 return z.get('bound')
