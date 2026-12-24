from util import *
from numba import njit
from scipy.optimize import linprog
d,a=load("P0024")
Q=len(a['population']);K=16;mass=a['population']*28/1e6;T=mass.sum()
unit=a['tariff']+np.vstack([np.zeros(K),a['feeder_price']])[a['origin']]
assert (a['readout']<0).all()
# 16 foods, 10 hinge terms. Eliminated using all 1024 affine cuts
bits=(np.arange(1024)[:,None]>>np.arange(10))%2
w=bits*a['readout']
cats=np.eye(5)[a['categories']].T
I=np.eye(K)
A=np.vstack([a['nutrition'],cats,-cats,I,-I,-I,I[:2],w@a['hinge_weights']])
rhs=np.r_[a['requirements'],a['category_lower'],-a['category_upper'],np.zeros(16),-a['upper'],-a['stock']/T,[5.,20.],d['threshold']-d['intercept']-w@a['hinge_bias']]
@njit
def paths(unit,x,mass,caps):
 shp=unit.shape;flow=np.zeros_like(unit);pot=np.zeros(shp[:2]);val=np.zeros((shp[0],shp[2]))
 minpos=1.e10
 for i in range(shp[0]):
  c=unit[i];f=flow[i];free=caps[i].copy()
  for j in range(shp[2]):
   p=0
   for r in range(1,3):
    if c[r,j]<c[p,j]:p=r
   f[p,j]=x[j]*mass[i];free[p]-=f[p,j]
  for s in range(100):
   p=np.argmin(free)
   idx=np.zeros((3,3),np.int32);delta=np.full((3,3),1e6)
   for l in range(3):
    for r in range(3):
     if l==r:continue
     for j in range(shp[2]):
      if f[l,j]>1e-10:
       v=c[r,j]-c[l,j]
       if v<delta[l,r]:delta[l,r]=v;idx[l,r]=j
   if free[p]>-1e-10:
    for l in range(3):
     if free[l]>1e-10:continue
     for r in range(3):
      if free[r]>1e-10:continue
      for z in range(3):
       if free[z]>1e-10:delta[l,z]=min(delta[l,z],delta[l,r]+delta[r,z])
    for l in range(3):
     v=1e6
     if free[l]<1e-10:
      for z in range(3):
       if free[z]>1e-10:v=min(v,delta[l,z])
      pot[i,l]=v
    for j in range(shp[2]):val[i,j]=min(c[0,j]+pot[i,0],c[1,j]+pot[i,1],c[2,j]+pot[i,2])
    break
   best=1e7;q=-1;r0=-1
   for z in range(3):
    if free[z]<1e-10:continue
    r=3-p-z
    if delta[p,z]<best:best=delta[p,z];q=z;r0=-1
    if delta[p,r]+delta[r,z]<best:best=delta[p,r]+delta[r,z];q=z;r0=r
   assert q>=0
   v=min(-free[p],free[q])
   if r0<0:
    j=idx[p,q];v=min(v,f[p,j]);f[p,j]-=v;f[q,j]+=v
   else:
    j=idx[p,r0];k=idx[r0,q]
    v=min(v,f[p,j],f[r0,k]);f[p,j]-=v;f[r0,j]+=v;f[r0,k]-=v;f[q,k]+=v
   free[p]+=v;free[q]-=v
  else:raise ValueError
 return flow,pot,val
if __name__=='__main__':
 slopes=(unit.min(axis=1)*mass[:,None]).sum(0)/T+a['supplier_price']
 for turn in range(10):
  res=linprog(slopes,A_ub=-A,b_ub=-rhs,bounds=[(None,None)]*K,method='highs')
  x=res.x;print('x',x,x.sum(),flush=True)
  f,p,s=paths(unit,x,mass,a['capacity'])
  costs=(unit*f).sum()+T*x@a['supplier_price']
  feed=np.bincount(a['origin'][:,1:].ravel()-1,weights=f[:,1:,:].sum(2).ravel())
  print('cost',costs,'slack',min(a['feeder_capacity']-feed),'dualgap',(unit*f).sum()+(p*a['capacity']).sum()-(s*mass[:,None]*x).sum(),'prices',p.min(),p.max(),flush=True)
  print('minflow',np.min(f[f>1e-10]),'mincap',np.min((a['capacity']-f.sum(2))[p<1e-10]))
  print('grad',np.max(abs(slopes-mass@s/T-a['supplier_price'])))
  if np.max(abs(slopes-mass@s/T-a['supplier_price']))<1e-6:
   print('active',np.flatnonzero(res.ineqlin.marginals<-1.e-8))
   np.savez_compressed("basis24.npz",support=f>1e-10,active=p>1e-10,rows=np.flatnonzero(res.ineqlin.marginals<-1e-8));break
  slopes=mass@s/T+a['supplier_price']

