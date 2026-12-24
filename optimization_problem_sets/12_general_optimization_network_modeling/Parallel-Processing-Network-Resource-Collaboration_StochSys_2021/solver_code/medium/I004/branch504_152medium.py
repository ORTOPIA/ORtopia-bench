"""P0504-medium. State projection covering one full three-level branch.
Use all direct descendants of 3 to cover branch 1, using exact symmetry
between queues 4 and 5. In branch 6 retain possible interference from
the untracked descendants of 7 and 10. A one-step residual certifies
every clipped count, even after successive over-relaxation.
"""
import json,math,time
import numpy as np
from numba import njit
from pathlib import Path
from jump504_151upper import data,baseline
from branch504_152large import tri
from jump504_151b import fork

@njit
def twins(cap):
 num=tri(cap,cap)+1
 z=np.empty((num,6),dtype=np.int64)
 for i in range(cap+1):
  for j in range(i+1):
   z[tri(i,j)]=np.array([i,j,tri(min(cap,i+1),j),tri(i,min(cap,j+1)),tri(max(i-1,0),j),tri(i,max(j-1,0))])
 return z

@njit
def solve(a,c,eta,dims,passes,omega,init):
 U,S,P,X,Y,C,J=dims
 c0,c1,c6,c3=c
 u0,s0,p0,x0,y0,f0,g0,i0,j0=init
 rates=np.array([a[0],a[0]+a[1],a[0]+a[2],a[0]+a[1]+a[4]])
 z=np.empty((4,U+S+P+Y+1))
 for r,lam in enumerate(rates):
  w=lam+2.+eta
  b=4./(w+math.sqrt(w*w-8.*lam))
  z[r]=2.*c[r]*(1.-b**np.arange(z.shape[1]))
 CF=twins(C);IJ=twins(J)
 cy=len(IJ)*len(CF);cx=cy*(Y+1);cp=cx*(X+1);cs=cp*(P+1);cu=cs*(S+1)
 vv=np.zeros(cu*(U+1))
 k0=u0*cu+s0*cs+p0*cp+x0*cx+y0*cy+tri(f0,g0)*len(IJ)+tri(i0,j0)
 denom=eta+a.sum()
 old=0.
 for rep in range(passes+1):
  k=-1;err=0.;final=rep==passes
  for u in range(U+1):
   du=cu*(u<U)
   for s in range(S+1):
    ds=cs*(s<S)
    for p in range(P+1):
     dp=cp*(p<P)
     for x in range(X+1):
      dx=cx*(x<X)
      for y in range(Y+1):
       dy=cy*(y<Y)
       for m in range(len(CF)):
        f,g,fi,gi,fo,go=CF[m]
        b1=x>0 and (y>0 or g>0)
        for r in range(len(IJ)):
         i,j,ii,ji,io,jo=IJ[r];k+=1
         b6=j>0
         self=vv[k]
         value=a[0]*vv[k+du]+a[1]*vv[k+ds]+a[2]*vv[k+dp]+a[3]*vv[k+dx]+a[4]*(vv[k+dy]+vv[k+(fi-m)*len(IJ)]+vv[k+(gi-m)*len(IJ)]+vv[k+ii-r]+vv[k+ji-r])
         den=denom
         if u and ((not s and not b1)or(not p and not b6)):
          value+=2.*(vv[k-cu] if u<U else min(vv[k-cu],self));den+=2.
         else:
          value+=z[0,u]
          if s and not b1:
           value+=2.*(vv[k-cs] if s<S else min(vv[k-cs],self));den+=2.
          else:
           value+=z[1,u+s]
           if x:
            value+=2.*(vv[k-cx] if x<X else min(vv[k-cx],self));den+=2.
           if y and not g:
            value+=2.*(vv[k-cy] if y<Y else min(vv[k-cy],self));den+=2.
           else:
            value+=z[3,u+s+y]
            if f:
             cand=vv[k+(fo-m)*len(IJ)];value+=2.*(cand if f<C else min(cand,self));den+=2.
            if g:
             cand=vv[k+(go-m)*len(IJ)];value+=2.*(cand if g<C else min(cand,self));den+=2.
          if p and not b6:
           value+=2.*(vv[k-cp] if p<P else min(vv[k-cp],self));den+=2.
          else:
           value+=z[2,u+p]
           if i:value+=2.*min(self,vv[k+io-r]);den+=2.
           if j:value+=2.*min(self,vv[k+jo-r]);den+=2.
         if final:err=max(err,den*self-value)
         else:vv[k]+=omega*(value/den-self)
  assert k+1==len(vv)
 return vv[k0],err,np.max(np.abs(vv)),len(vv)

def run(dims=(10,7,7,5,4,3,4),passes=350,omega=1.25):
 h,lam,q,ch,eta,div=data('medium')
 assert all(tuple(ch[i])==val for i,val in [(0,(1,6)),(1,(2,3)),(3,(4,5)),(6,(7,10)),(7,(8,9)),(10,(11,12))])
 indices=[0,1,6,2,3,4,5,7,10]
 assert all(lam[indices[4:]]==lam[3])
 a=lam[indices];c=np.array([h[ch[i]].sum()-h[i] for i in (0,1,6,3)])
 assert c.min()>0
 assert all(q[indices]<=np.array([*dims[:5],dims[5],dims[5],dims[6],dims[6]]))
 start=time.time()
 v,e,n,size=solve(a,c,eta,np.array(dims),passes,omega,q[indices])
 print('top',v/div,'residual',e/eta/div,'size',size,'time',time.time()-start,flush=True)
 assert np.isfinite(e)and n<1.e4
 gs=[]
 for i in (7,10):
  x,y=ch[i];coeff=h[x]+h[y]-h[i];assert coeff>0
  a=np.array([lam[0]+lam[6],lam[i],lam[x],lam[y]])
  init=(int(q[0]+q[6]),int(q[i]),int(q[x]),int(q[y]))
  w=sum(a[:2])+2.+eta
  b=4./(w+math.sqrt(w*w-8.*sum(a[:2])))
  z=1.-b**np.arange(4*15+1)
  vl,it=fork(a,eta,coeff,z,init,(30,15,15,15),800)
  gs.append(vl/div)
 previous=baseline('medium')
 upper=previous-sum(gs)-(v-(e+1.e-8)/eta)/div+1.e-5
 record=dict(upper_bound=upper,baseline=previous,lower_nodes=gs,region_gain=(v-(e+1.e-8)/eta)/div,dims=dims,states=size,passes=passes,omega=omega,max_residual=e,norm=n)
 print(record,flush=True)
 Path('branch504_152medium_'+'_'.join(map(str,dims))+'.json').write_text(json.dumps(record))
 return record
