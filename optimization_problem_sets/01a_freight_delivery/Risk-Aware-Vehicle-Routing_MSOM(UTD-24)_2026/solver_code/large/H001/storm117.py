"""Directed risk routing. Recompute all 24 scenario costs exactly for each
neighborhood rather than using an average travel cost. Segment interchanges
include empty segments and exchanges of complete route tails.
"""
import sys,time,os,math
import numpy as np
from pathlib import Path
from numba import njit
import weather84
from risk41 import arcs
@njit
def setup(k,X,L,C,F,B,D,W,who,pos):
 path=X[k];N=L[k]
 for u in range(N+1):
  i=path[u];j=path[u+1]
  who[i]=k;pos[i]=u
  F[k,u+1]=F[k,u]+C[i,j]
  B[k,u+1]=B[k,u]+C[j,i]
  W[k,u+1]=W[k,u]+D[j]
@njit
def improve(X,L,C,D,Q,near,base,seed,nstep,span):
 np.random.seed(seed)
 K,N=X.shape;T=len(base)
 F=np.zeros((K,N,T));B=np.zeros_like(F);W=np.zeros((K,N),np.int64)
 who=np.zeros(len(D),np.int64);pos=who.copy()
 for k in range(K):setup(k,X,L,C,F,B,D,W,who,pos)
 old=np.empty((K,T));arr=np.arange(1,len(D))
 for rd in range(nstep):
  np.random.shuffle(arr);changes=0
  for k in range(K):old[k]=F[k,L[k]+1]+base
  for ix in arr:
   a=who[ix];i=pos[ix]-1
   A=X[a];na=L[a]
   best=-1.e-8;typ=-1;bb=0;ii=0;jj=0;ll=0;rr=0
   for nb in near[ix]:
    if nb==ix or not nb:continue
    b=who[nb];j=pos[nb]-1
    V=X[b];nv=L[b]
    if a==b:
     p=min(i,j)+1;q=max(i,j)+1
     score=0.
     for t in range(T):
      diff=C[A[p-1],A[q],t]+C[A[p],A[q+1],t]+B[a,q,t]-B[a,p,t]-F[a,q+1,t]+F[a,p-1,t]
      score+=max(0.,old[a,t]+diff)-max(0.,old[a,t])
     if score<best:
      best=score;typ=1;ii=p;jj=q;bb=b
     for h in range(1,min(na-i,span)+1):
      # Move ix..ix+h-1 after nb or just before it.
      q=i+h
      for p in range(j,j+2):
       if i<=p<=q:continue
       score=0.
       for t in range(T):
        diff=C[A[i],A[q+1],t]-C[A[i],A[i+1],t]-C[A[q],A[q+1],t]+C[A[p],A[i+1],t]+C[A[q],A[p+1],t]-C[A[p],A[p+1],t]
        score+=max(0.,old[a,t]+diff)-max(0.,old[a,t])
       if score<best:
        best=score;typ=2;ii=i;jj=p;ll=h;bb=b
    else:
     for u0 in range(min(na-i,span)+2):
      h=na-i if u0>min(na-i,span) else u0
      for v0 in range(min(nv-j,span)+2):
       g=nv-j if v0>min(nv-j,span) else v0
       if not (g or h):continue
       x=i+h;y=j+g
       delta=W[b,y]-W[b,j]-W[a,x]+W[a,i]
       if W[a,na]+delta>Q or W[b,nv]-delta>Q:continue
       score=0.
       for t in range(T):
        u=C[A[i],V[j+1],t]+C[V[y],A[x+1],t]+F[b,y,t]-F[b,j+1,t] if g else C[A[i],A[x+1],t]
        v=C[V[j],A[i+1],t]+C[A[x],V[y+1],t]+F[a,x,t]-F[a,i+1,t] if h else C[V[j],V[y+1],t]
        z=old[a,t];zz=old[b,t]
        score+=max(0.,z+u+F[a,i,t]-F[a,x+1,t])-max(0.,z)+max(0.,zz+v+F[b,j,t]-F[b,y+1,t])-max(0.,zz)
       if score<best:
        best=score;typ=3;ii=i;jj=j;ll=h;rr=g;bb=b
   if typ<0:continue
   changes+=1
   if typ==1:A[ii:jj+1]=A[ii:jj+1][::-1].copy()
   elif typ==2:
    tmp=A[ii+1:ii+ll+1].copy()
    if jj<ii:
     A[jj+ll+1:ii+ll+1]=A[jj+1:ii+1].copy()
     A[jj+1:jj+ll+1]=tmp
    else:
     A[ii+1:jj-ll+1]=A[ii+ll+1:jj+1].copy()
     A[jj-ll+1:jj+1]=tmp
   else:
    V=X[bb];nv=L[bb];tmp=A[ii+1:ii+ll+1].copy()
    A[ii+rr+1:na-ll+rr+2]=A[ii+ll+1:na+2].copy()
    A[ii+1:ii+rr+1]=V[jj+1:jj+rr+1]
    V[jj+ll+1:nv-rr+ll+2]=V[jj+rr+1:nv+2].copy()
    V[jj+1:jj+ll+1]=tmp
    L[bb]+=ll-rr;L[a]+=rr-ll
    setup(bb,X,L,C,F,B,D,W,who,pos);old[bb]=base+F[bb,L[bb]+1]
   setup(a,X,L,C,F,B,D,W,who,pos);old[a]=base+F[a,L[a]+1]
  if not changes:break
 return np.maximum(0.,old).sum()
def calc(X,L,C,d,a):
 out=[];val=[]
 for k,j in enumerate(np.argsort(-L)):
  p=X[j,:L[j]+2];assert p[0]==p[-1]==0
  out.extend((k,u,v)for u,v in zip(p,p[1:]))
  val.append(np.maximum(0.,a['intercept']-d['tau']+C[p[:-1],p[1:]].sum(0)))
 tr,fr,to=np.array(out).T
 return dict(truck=tr,tail=fr,head=to,u=np.array(val),binary_error=np.zeros(len(fr)))
def solve(n,d,a,out,deadline):
 assert n=='P0084-large'
 f=Path(os.environ['OR_ROOT'])/'runs'/(n+'_100')/'solution.npz'
 with np.load(f)as z:s=dict(z)
 v=weather84.verify(d,a,s);assert v['passed']
 rnd=int(os.environ['OR_ATTEMPT'])*1357
 for zf in (f.parent.parent).glob(n+'_*/solution.npz'):
  try:
   with np.load(zf,allow_pickle=False)as z:prior=dict(z)
   score=weather84.verify(d,a,prior)
   if score['passed']and score['objective']<v['objective']:s=prior;v=score
  except (KeyError,AssertionError,IndexError,ValueError):pass
 X=np.zeros((4,d['customers']+3),np.int64)
 L=np.zeros(4,np.int64)
 for k in range(4):
  q=s['truck']==k;succ=dict(zip(s['tail'][q],s['head'][q]))
  u=0
  while succ[u]:
   u=succ[u];L[k]+=1;X[k,L[k]]=u
 dist,fee,cell=arcs(a);C=np.ascontiguousarray(fee[:,:,None]*a['severity'].T[cell]);D=np.r_[0,a['demand']];cap=d['capacity']
 near=np.ascontiguousarray(np.argsort(dist,axis=1)[:,1:31])
 rng=np.random.default_rng(183042+rnd)
 base=a['intercept']-d['tau'];weight=d['rho']/(d['scenarios']+1)
 best=v['objective'];bx=X.copy();bl=L.copy();bs=s
 hold=best;hx=bx.copy();hl=bl.copy();last=0
 # Guided local search with dynamic edge penalties and repeated descent
 # under the unmodified scenario loss before accepting any candidate.
 pen=np.zeros(C.shape[:2])
 near_fee=np.argsort(C.mean(2),axis=1)[:,:31].copy()
 normal=np.median(C.mean(2)[np.arange(len(near)),near[:,0]])
 print('weather objective',best,'normal',normal,flush=True)
 for it in range(3200):
  if time.time()>deadline-27:break
  if it%(53+rnd%80)==0:
   pen*=.14;X=bx.copy();L=bl.copy()
  arc1=np.concatenate([X[k,:L[k]+1]for k in range(4)])
  arc2=np.concatenate([X[k,1:L[k]+2]for k in range(4)])
  # Focus edge penalties on scenarios that currently contribute to
  # each truck's loss, including scenarios near its loss threshold.
  risk=np.empty(len(arc1));off=0
  for k in range(4):
   count=L[k]+1
   arc=C[arc1[off:off+count],arc2[off:off+count]]
   margin=base+arc.sum(axis=0)
   exposure=.05+(margin>=0)+.35*(margin>-.2)
   risk[off:off+count]=arc@exposure/exposure.sum()
   off+=count
  util=risk/(1.+pen[arc1,arc2])
  order=np.argsort(-util*rng.uniform(.88,1.12,len(util)))[:4+it%16]
  pen[arc1[order],arc2[order]]+=1.
  V=C+(.35+1.10*(it%17)/16.)*normal*pen[:,:,None]
  nb=near_fee if it%4 else near
  improve(X,L,V,D,cap,nb[:,:17],base,it+3391+rnd,9,3)
  TX=X.copy();TL=L.copy()
  value=improve(TX,TL,C,D,cap,nb[:,:19]if it%9 else near,base,it+1489+rnd,21,4 if it%9 else 8)*weight
  if value<best-1.e-8:
   ss=calc(TX,TL,C,d,a);v=weather84.verify(d,a,ss)
   assert v['passed'] and abs(v['objective']-value)<1.e-6,(v,value)
   best=v['objective'];bx=TX.copy();bl=TL.copy();bs=ss;last=it
   X=bx.copy();L=bl.copy()
   np.savez_compressed(Path(out)/'route114.npz',**ss)
   print('new guided route',it,best,TL,time.time(),flush=True)
  if it-last>1450:break
 return dict(solution=bs,method='Weather-specific exposure penalties with inter-route exchanges and independent reevaluation of every weather scenario')