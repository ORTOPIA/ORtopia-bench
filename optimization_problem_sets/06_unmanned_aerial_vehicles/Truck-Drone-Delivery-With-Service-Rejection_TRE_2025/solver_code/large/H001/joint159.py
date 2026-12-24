from decode159 import *
import basis159 as source
def encode(D,modes):
 z=D['z'].copy();E=D['E'];F=D['F'];stride=D['stride'];V=N+2
 clk=z[K*stride:K*stride+V];clk[:]=0;clk[-1]=490
 reject=z[-N:];reject[:]=1
 drone=travel=0.
 for k,(p,f) in enumerate(zip(D['paths'],modes)):
  b=z[k*stride:(k+1)*stride];b[:]=0;b[-1]=1.
  target=-1
  for i,j in zip(p[:-1],p[1:]):
   b[D['ids'][i,j]]=1
   if j!=V-1:b[2*E+F+j-1]=1
   if i==target:target=-1
   if i in f:
    assert target<0
    m,target=f[i]
    assert reject[m-1]==1;reject[m-1]=0
    b[2*E+D['lookup'][i,m,target]]=1
    b[2*E+F+N+m-1]=1
    clk[m]=clk[i]+D['fly'][i,m]
    drone+=D['fly'][i,m]+D['fly'][m,target]
    clk[target]=max(clk[target],clk[m]+D['fly'][m,target])
   if target==-1:b[E+D['ids'][i,j]]=1
   travel+=D['road'][i,j]
   clk[j]=max(clk[j],clk[i]+D['road'][i,j])
   if j!=V-1:
    assert reject[j-1]==1;reject[j-1]=0
  if clk[-1]>490+1.e-8:return 1.e8,None
 z[-2*N:-N]=np.maximum(0.,clk[1:-1]-D['due'][1:-1])
 value=.81*travel+.43*drone+D['pen'][1:-1]@reject+D['fee'][1:-1]@z[-2*N:-N]
 return value,z
