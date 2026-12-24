"""P0504-large. Independent subtree value certificates on a symmetry quotient."""
import json,math,time
import numpy as np
from numba import njit
from pathlib import Path
from jump504_151upper import data,baseline,rg

@njit
def tri(x,y):
 a=max(x,y);b=min(x,y)
 return a*(a+1)//2+b

@njit
def pair(s,x,y):
 z=tri(x,y)
 return tri4(s,z)

@njit
def tri4(a,b):return a+b*1000

@njit
def graph(U,S,X):
 n=(X+2)*(X+1)//2
 m=n*(S+1)
 count=m*(m+1)//2
 tup=np.empty((m,3),np.int64)
 for s in range(S+1):
  for x in range(X+1):
   for y in range(x+1):tup[s*n+tri(x,y)]=np.array((s,x,y))
 M=(U+1)*count
 # Arcs to arrival successors and strict or optional service predecessors.
 succ=np.empty((M,7),np.int32)
 countR=np.zeros(M,np.int32)
 dep=np.full((M,4),-1,np.int32)
 opt=np.zeros((M,4),np.bool_)
 coords=np.empty((M,3),np.int32)
 for u in range(U+1):
  for a in range(m):
   s,x,y=tup[a]
   for b in range(a+1):
    t,i,j=tup[b]
    k=u*count+tri(a,b);at=0
    succ[k,0]=k+count if u<U else k
    coords[k,0]=u;coords[k,1]=s;coords[k,2]=t
    forced=u>0 and ((s==0 and y==0)or(t==0 and j==0))
    if forced:dep[k,0]=k-count;opt[k,0]=u==U
    for z in range(2):
     h0,h1,h2=tup[a if z==0 else b]
     own=a if z==0 else b
     other=b if z==0 else a
     succ[k,1+3*z]=u*count+tri(own+n,other) if h0<S else k
     succ[k,2+3*z]=u*count+tri(h0*n+tri(h1+1,h2),other) if h1<X else k
     succ[k,3+3*z]=u*count+tri(h0*n+tri(h1,h2+1),other) if h2<X else k
     if forced:continue
     if h0 and not h2:
      dep[k,at]=u*count+tri(own-n,other);opt[k,at]=h0==S;at+=1
     else:
      if h1:
       dep[k,at]=u*count+tri(h0*n+tri(h1-1,h2),other);opt[k,at]=h1==X;at+=1
      if h2:
       dep[k,at]=u*count+tri(h0*n+tri(h1,h2-1),other);opt[k,at]=h2==X;at+=1
     if h2:coords[k,z+1]=-1-h0
    if forced:coords[k,0]=-1-u
 return succ,dep,opt,coords

@njit
def reward(c1,c2,coords,lam,eta):
 p=np.empty(len(coords))
 w=2.+lam+eta
 b1=4./(w+math.sqrt(w*w-8.*lam))
 w+=lam/14.
 b2=4./(w+math.sqrt(w*w-8.*(lam+lam/14.)))
 for k in range(len(coords)):
  u,x,y=coords[k]
  if u<0:p[k]=0.;continue
  val=c1*(1.-b1**u)
  if x<=0:
   s=0 if x==0 else -x-1
   val+=c2*(1.-b2**(u+s))
  if y<=0:
   t=0 if y==0 else -y-1
   val+=c2*(1.-b2**(u+t))
  p[k]=2.*val
 return p

@njit
def solve(A,eta,rate,init,succ,dep,opt,reward,passes,omega):
 # A=first excluded ancestor level. V(A)=0, guaranteed nonnegative remaining savings.
 M=len(succ)
 V=np.zeros((M,A))
 rhs=np.zeros(A);old=0.
 LA=rate*12.;L=rate*8.
 diag=L+LA+eta
 den=np.zeros(A);gamma=np.zeros(A)
 for j in range(A-1,0,-1):
  den[j]=1./(diag+2.-(LA*gamma[j+1]if j<A-1 else 0.))
  gamma[j]=2.*den[j]
 for rep in range(passes):
  for k in range(M):
   k0,k1,k2,k3,k4,k5,k6=succ[k]
   for r in range(A):
    rhs[r]=rate*(2.*V[k0,r]+V[k1,r]+V[k2,r]+V[k3,r]+V[k4,r]+V[k5,r]+V[k6,r])
   # Eliminate all positive ancestor levels.
   add=0.
   for r in range(A-1,0,-1):
    add=(rhs[r]+LA*add)*den[r]
    rhs[r]=add
   d=diag-LA*gamma[1];s=rhs[0]+LA*add+reward[k]
   for h in range(4):
    nxt=dep[k,h]
    if nxt<0:break
    q=V[nxt,0]
    if not opt[k,h] or q<V[k,0]:d+=2.;s+=2.*q
   value=s/d
   V[k,0]+=omega*(value-V[k,0])
   for r in range(1,A):
    value=value*gamma[r]+rhs[r];V[k,r]+=omega*(value-V[k,r])
  if rep%10==9:
   cur=V[init,1]
   if abs(cur-old)<1.e-10 and rep>70:break
   old=cur
 # Full one-step Bellman residual, reinstate omitted optional cap self loops.
 deficit=0.
 for k in range(M):
  k0,k1,k2,k3,k4,k5,k6=succ[k]
  for r in range(A):
   q=V[k,r]
   val=rate*(2.*V[k0,r]+V[k1,r]+V[k2,r]+V[k3,r]+V[k4,r]+V[k5,r]+V[k6,r])
   if r<A-1:val+=LA*V[k,r+1]
   val-=diag*q
   if r:val+=2.*(V[k,r-1]-q)
   else:
    val+=reward[k]
    for h in range(4):
     nxt=dep[k,h]
     if nxt>=0:
      rem=V[nxt,0]-q
      val+=2.*(min(0.,rem) if opt[k,h] else rem)
   deficit=max(deficit,-val)
 return V[init,1],deficit,np.max(np.abs(V)),rep+1

def run(dims=(10,6,4,28),passes=350,omega=1.15):
 U,S,X,A=dims
 start=time.time()
 G=graph(U,S,X)
 h,lam,q,ch,eta,div=data('large')
 rate=lam[3]
 assert all(lam[[0,1,2,3,4,5,6,7,8]]==np.array([8,4,2,1,1,1,1,1,1])*rate)
 print('state size',len(G[0])*A,flush=True)
 n=(X+1)*(X+2)//2
 N=(n*(S+1));count=N*(N+1)//2
 out=[]
 for i in (2,9):
  t=time.time();u,v=ch[i]
  def branch(j):
   x,y=ch[j]
   return q[j]*n+tri(q[x],q[y])
  init=q[i]*count+tri(branch(u),branch(v))
  rewardv=reward(h[u]+h[v]-h[i],sum(h[ch[u]])-h[u],G[3],rate*14.,eta)
  val,err,norm,it=solve(A,eta,rate,init,*G[:3],rewardv,passes,omega)
  print(i,val/div,err/eta/div,norm,it,time.time()-t,flush=True)
  if not np.isfinite(norm)or norm>1.e4:return
  out.append((val,err,norm,it))
 val1=rg();mean=baseline('large')-val1-2*sum(a-(e+1.e-8)/eta for a,e,_,_ in out)/div+1.e-5
 print('upper',mean,'seconds',time.time()-start,flush=True)
 record=dict(dims=dims,passes=passes,omega=omega,subtrees=out,root=val1,upper_bound=mean)
 Path('branch504_152large_'+'_'.join(map(str,dims))+'.json').write_text(json.dumps(record))
 return record
