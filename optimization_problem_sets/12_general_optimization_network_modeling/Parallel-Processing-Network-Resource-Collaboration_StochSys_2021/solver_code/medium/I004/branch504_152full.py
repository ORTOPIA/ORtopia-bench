"""Full P0504 medium policy with all 13 queues represented by saturated counts."""
from branch504_152large import tri
from branch504_152medium import twins
from jump504_151upper import data,baseline
import numpy as np,math,json,time
from pathlib import Path
from numba import njit

@njit
def local(suv,xy,succ,relax,covers,credit,dims,rate,h,eta):
 pass

@njit
def region(U,S,X,Y,C,P,I,F,q):
 L=(S+1)*(X+1)*(Y+1)*(tri(C,C)+1)
 n=(tri(F,F)+1);m=(I+1)*n;b=tri(m-1,m-1)+1
 R=b*(P+1)
 left=np.empty((L,5),np.int64);right=np.empty((R,7),np.int64)
 ld=np.full((L,3),-1,np.int64);rd=np.full((R,4),-1,np.int64)
 lo=np.zeros((L,3),np.bool_);ro=np.zeros((R,4),np.bool_)
 lc=np.empty(L,np.bool_);rc=np.empty(R,np.bool_)
 lrow=np.full((L,2),-1,np.int64);rrow=np.full((R,3),-1,np.int64)
 tc=twins(C);tf=twins(F)
 py=len(tc);px=py*(Y+1);ps=px*(X+1)
 for s in range(S+1):
  for x in range(X+1):
   for y in range(Y+1):
    for z in range(len(tc)):
     a=s*ps+x*px+y*py+z
     f,g,fi,gi,fo,go=tc[z]
     left[a,0]=a+ps*(s<S);left[a,1]=a+px*(x<X);left[a,2]=a+py*(y<Y)
     left[a,3]=a+fi-z;left[a,4]=a+gi-z
     full=x>0 and (y>0 or g>0)
     lc[a]=s>0 or full
     if s and not full:
      ld[a,0]=a-ps;lo[a,0]=s==S
     else:
      lrow[a,0]=s
      d=0
      if x:ld[a,d]=a-px;lo[a,d]=x==X;d+=1
      if y and not g:
       ld[a,d]=a-py;lo[a,d]=y==Y
      else:
       lrow[a,1]=s+y
       if f:ld[a,d]=a+fo-z;lo[a,d]=f==C;d+=1
       if g:ld[a,d]=a+go-z;lo[a,d]=g==C
 for p in range(P+1):
  for k in range(m):
   for l in range(k+1):
    a=p*b+tri(k,l)
    right[a,0]=a+b*(p<P)
    full=(k>=n or tf[k%n,1]>0) and (l>=n or tf[l%n,1]>0)
    rc[a]=p>0 or full
    serve=p>0 and not full
    if serve:rd[a,0]=a-b;ro[a,0]=p==P
    else:rrow[a,0]=p
    d=0
    for z in range(2):
     own=k if z==0 else l
     other=l if z==0 else k
     v=own//n;e=own%n
     f,g,fi,gi,fo,go=tf[e]
     right[a,1+3*z]=p*b+tri(own+n,other) if v<I else a
     right[a,2+3*z]=p*b+tri(own+fi-e,other)
     right[a,3+3*z]=p*b+tri(own+gi-e,other)
     if serve:continue
     if v and not g:
      rd[a,d]=p*b+tri(own-n,other);ro[a,d]=v==I;d+=1
     else:
      rrow[a,1+z]=v+p
      if f:rd[a,d]=p*b+tri(own+fo-e,other);ro[a,d]=f==F;d+=1
      if g:rd[a,d]=p*b+tri(own+go-e,other);ro[a,d]=g==F;d+=1
 init=(q[0],q[1]*ps+q[2]*px+q[3]*py+tri(q[4],q[5]),q[6]*b+tri(q[7]*n+tri(q[8],q[9]),q[10]*n+tri(q[11],q[12])))
 return left,right,ld,rd,lo,ro,lc,rc,lrow,rrow,init

@njit
def evaluate(U,a,eta,passes,omega,left,right,ld,rd,lo,ro,lc,rc,lrow,rrow,init):
 L=len(left);R=len(right)
 v=np.zeros((U+1)*L*R)
 c=np.array([2.75,.5,2.,3.5,.5])
 lam=np.array([4.,6.,7.,6.,7.])*a
 z=np.empty((5,200))
 for k in range(5):
  w=2.+eta+lam[k];t=4./(w+math.sqrt(w*w-8.*lam[k]))
  z[k]=2.*c[k]*(1.-t**np.arange(200))
 gL=np.zeros((U+1,L));gR=np.zeros((U+1,R))
 for u in range(U+1):
  for l in range(L):
   for j in range(2):
    if lrow[l,j]>=0:gL[u,l]+=z[j+1,lrow[l,j]+u]
  for r in range(R):
   for j in range(3):
    if rrow[r,j]>=0:gR[u,r]+=z[3+min(j,1),rrow[r,j]+u]
 err=0.
 for rep in range(passes+1):
  final=rep==passes
  for u in range(U+1):
   dm=R*L*(u<U)
   for l in range(L):
    start=(u*L+l)*R
    ls0,ls1,ls2,ls3,ls4=left[l]
    ls0=(ls0+u*L)*R;ls1=(ls1+u*L)*R;ls2=(ls2+u*L)*R;ls3=(ls3+u*L)*R;ls4=(ls4+u*L)*R
    for r in range(R):
     k=start+r;q=v[k];den=eta+19.*a
     rs0,rs1,rs2,rs3,rs4,rs5,rs6=right[r]
     x=a*(4.*v[k+dm]+2.*(v[ls0+r]+v[ls1+r]+v[start+rs0])+v[ls2+r]+v[ls3+r]+v[ls4+r]+v[start+rs1]+v[start+rs2]+v[start+rs3]+v[start+rs4]+v[start+rs5]+v[start+rs6])
     if u and not (lc[l] and rc[r]):
      x+=2.*(v[k-R*L] if u<U else min(q,v[k-R*L]));den+=2.
     else:
      x+=z[0,u]+gL[u,l]+gR[u,r]
      for d in range(3):
       i=ld[l,d]
       if i<0:break
       f=v[(u*L+i)*R+r]
       x+=2.*(f if not lo[l,d] else min(q,f));den+=2.
      for d in range(4):
       i=rd[r,d]
       if i<0:break
       f=v[start+i]
       x+=2.*(f if not ro[r,d] else min(q,f));den+=2.
     if final:err=max(err,den*q-x)
     else:v[k]+=omega*(x/den-q)
 return v[(init[0]*L+init[1])*R+init[2]],err,np.max(np.abs(v)),len(v)

def run(dims,passes=260,omega=1.23):
 h,lam,q,ch,eta,div=data('medium')
 assert list(ch[:,0])==[1,2,-1,4,-1,-1,7,8,-1,-1,11,-1,-1]
 assert list(ch[:,1])==[6,3,-1,5,-1,-1,10,9,-1,-1,12,-1,-1]
 assert np.all(lam==lam[3]*np.array([4,2,2,1,1,1,2,1,1,1,1,1,1]))
 assert list(h)==[2.,2.75,1.25]*4+[2.]
 U,S,X,Y,C,P,I,F=dims
 assert np.all(q<=np.array([U,S,X,Y,C,C,P,I,F,F,I,F,F]))
 G=region(*dims,q)
 print('states',(U+1)*len(G[0])*len(G[1]),flush=True)
 t=time.time()
 v,e,n,N=evaluate(U,lam[3],eta,passes,omega,*G)
 assert np.isfinite(n)and n<1.e4
 b=baseline('medium')
 res=dict(upper_bound=b-(v-(e+1.e-8)/eta)/div+1.e-5,baseline=b,uncorrected_gain=v/div,max_residual=e,dims=dims,norm=n,states=N,passes=passes,omega=omega)
 print(res,time.time()-t,flush=True)
 Path('branch504_152full_'+'_'.join(map(str,dims))+'.json').write_text(json.dumps(res))
 return res
