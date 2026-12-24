from fractions import Fraction as F
import math, itertools, collections
import numpy as np
from itertools import product
from scipy.optimize import minimize

def solve(C):
    L,mid,H=map(F,C['support']);stock=F(C['warehouse_stock'])
    p=[F(q['lower_bin_probability'])for q in C['stores']]
    f=[r/(mid-L) for r in p]
    means=[r*(mid+L)/2+(1-r)*(mid+H)/2 for r in p]
    c=F(C['shipping_cost']);b=F(C['shortage_cost']);h=F(C['holding_cost']);a=[x*(b+h)for x in f]
    assert all(y>F(3,4)for y in p)and mid-L==H-mid and b==4 and h==1 and c==F(1,4)
    def G(i,x):
     assert L<=x<=mid
     return b*(means[i]-x)+a[i]*(x-L)**2/2
    bins=8
    r=np.array(list(product(range(bins+1),repeat=4)))
    f0=np.array(f,dtype=float);a0=5*f0;m0=np.array(means,dtype=float)
    def approx(x):
     budget=float(stock)-sum(x)
     width=(x-.1)/bins
     y=np.where(r>0,(r-.5)*width,0.)
     weights=np.prod(np.where(r>0,f0*width,1-f0*(x-.1)),axis=1)
     mask=np.ones_like(y,dtype=bool)
     for _ in range(4):
      mult=(budget+np.sum((y-.1)*mask,axis=1))/np.sum(mask/a0,axis=1)
      target=.1+np.minimum(3.75,mult[:,None])/a0
      mask=y<=target
     z=np.maximum(target,y)
     val=.25*(sum(x)+np.sum(z-y,axis=1))+np.sum(4*(m0-z)+a0*(z-.1)**2/2+np.where(r>0,a0*width**2/24,0),axis=1)
     return np.sum(4*(m0-x)+a0*(x-.1)**2/2)+np.dot(weights,val)
    res=minimize(approx,[3.72,3.35,3.50,3.37],method='BFGS')
    x=[F(round(100000*v),100000)for v in res.x];budget=stock-sum(x);assert budget>0
    stores=range(4)
    lo=hi=sum(G(i,x[i])for i in stores)
    hi+=c*sum(x)
    gradient=[-b+a[i]*(x[i]-L)for i in stores]
    mass=top=F(0);xx=[x[i]-L for i in stores];width=[z/bins for z in xx]
    table=[]
    for i in stores:
     table.append([(1-f[i]*xx[i],F(0),F(0))]+[(f[i]*width[i],(2*j-1)*width[i]/2,width[i]**2/12)for j in range(1,bins+1)])
    for row in product(range(bins+1),repeat=4):
     prob,Y,V=zip(*(table[i][row[i]]for i in stores))
     prob=math.prod(prob);mass+=prob
     # upper bound. Water-fill to the mean leftovers in this cell.
     active=list(stores)
     while True:
      mul=min(b-c,(budget+sum(Y[i]-L for i in active))/sum(1/a[i]for i in active))
      keep=[i for i in active if Y[i]<=L+mul/a[i]]
      if keep==active:break
      active=keep
     shipments=[L+mul/a[i]-Y[i]if i in active else F(0)for i in stores]
     # Fix both warehouse and store nonnegative shipment multipliers by demand cell (not by actual first action).
     k=b-mul;top=max(top,k)
     kk=[min(k,b-a[i]*(Y[i]-L)) for i in stores]
     theta=[L+(b-kk[i])/a[i]for i in stores]
     assert c<=k<=b and all(0<=u<=k for u in kk)
     lo+=prob*(sum(G(i,theta[i])+kk[i]*(theta[i]-Y[i])for i in stores)+k*sum(x)-(k-c)*stock)
     for i in stores:
      gradient[i]+=prob*(k if row[i]==0 else k-kk[i])
     assert min(shipments)>=0 and sum(shipments)<=budget
     hi+=prob*(c*sum(shipments)+sum(G(i,Y[i]+shipments[i])+a[i]*V[i]/2 for i in stores))
    assert mass==1 and top<=b
    penalty=F(0)
    for i in stores:
     curv=(b+h-top)*f[i]
     assert L < x[i]-gradient[i]/curv < mid
     penalty+=gradient[i]**2/(2*curv)
    lo-=penalty
    return F(math.floor(lo*10000000),10000000), F(math.ceil(hi*10000000),10000000)
