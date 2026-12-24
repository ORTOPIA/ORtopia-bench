"""Optimal SOCP by an exactly reconstructed basis of 18 active equations."""
from util import *
import reroute77
pid='P0077';d,a=load(pid)
h,k=a['mean'].shape;n=h*k;q=d['factors']
mean=a['mean'].ravel();beta=a['beta'].reshape(n,3);D=a['loading'];idx=a['factor']
assert n==1023120 and q==18 and idx.shape==(n,3)
from scipy import sparse
def grp(i,j):return i*(d['stations']-1)+j-(j>i)
g1=grp(a['origin'][:,None],a['via']);g2=grp(a['via'],a['dest'][:,None])
def solve(A,b):
 a=[list(x)+[v] for x,v in zip(A,b)]
 for j in range(q):
  t=next(t for t in range(j,q) if a[t][j]);a[t],a[j]=a[j],a[t];p=a[j][j]
  a[j]=[y/p for y in a[j]]
  for i in range(q):
   if i==j:continue
   u=a[i][j];a[i]=[x-u*y for x,y in zip(a[i],a[j])]
 return [t[-1]for t in a]
def integers(v):
 u=np.ldexp(v,59)
 assert np.all(np.abs(u)<2**63) and np.all(u==np.rint(u))
 return u.astype('i8')
def dot(u,v):
 return F(sum(map(lambda x,y:int(x)*int(y),integers(u),integers(v))),1<<118)
def total(u):return F(sum(map(int,integers(u))),1<<59)
def vector(row):
 p=[F(0)]*q
 for j,v in zip(idx[row],D[row]):p[j]+=F(v)
 return p
def leg(row,r):
 t,i=divmod(int(row),k);s=t*k
 if r==0:return [(row,a['route_risk'][i,0])]
 return [(s+g1[i,r-1],a['route_risk'][i,r]),(s+g2[i,r-1],a['transfer_risk'][i])]
def coeff(row,r):
 p=[F(0)]*q
 for v,t in leg(row,r):p=[x+F(t)*y for x,y in zip(p,vector(v))]
 return p
orig=np.load('support77.npy')
assert len(orig)==n and orig.min()>=0 and orig.max()<=2
local=np.array([1091103,1113270,1139044,1169196,1175505,1200876,1660243,1787348,1904116])-n
L=np.array([78675,154109,312997,671161,788735,873313,955617,957871])
H=np.array([2,1,2,1,0,2,0,2])
assert np.all(orig[L]!=H)
A=[[-x for x in vector(i)] for i in local]
B=[F(str(d['local_bound']))*F(mean[i])for i in local]
A.append([total(D[idx==j]) for j in range(q)])
B.append(F(str(d['total_upper']))*total(mean))
for i,r in zip(L,H):
 A.append([x-y for x,y in zip(coeff(i,orig[i]),coeff(i,r))])
 B.append(F(mean[i])*(F(beta[i,r])-F(beta[i,orig[i]])))
Z=solve(A,B)
assert sum(x*x for x in Z)<F(str(d['rho']))**2
assert all(sum(x*y for x,y in zip(a1,Z))==b1 for a1,b1 in zip(A,B))
def lo(x):return np.nextafter(x,-np.inf)
def hi(x):return np.nextafter(x,np.inf)
z=np.array([float(x)for x in Z])
def faces():
 lower=np.zeros(n);upper=np.zeros(n)
 for f,v in zip(idx.T,D.T):
  lower=lo(lower+lo(np.where(v<0,hi(z[f]),lo(z[f]))*v))
  upper=hi(upper+hi(np.where(v>0,hi(z[f]),lo(z[f]))*v))
 # Check all inactive local and period constraints. Positive mean permits termwise relative inflation.
 cap=lo(lo(d['local_bound'])*mean)
 slack=np.minimum(cap-upper,cap+lower);slack[local]=1
 assert slack.min()>0,slack.min()
 tol=1e-9
 day=mean.reshape(h,k).sum(1)
 # 20,880 terms, unit roundoff 2^-53, absolute sum bounded by 10 per entry
 assert max(np.abs(lower).max(),np.abs(upper).max(),mean.max())<10
 assert np.all(np.maximum(-lower.reshape(h,k).sum(1),upper.reshape(h,k).sum(1))+tol*k<d['period_bound']*day)
 R=a['route_risk'];P=a['transfer_risk']
 assert np.min(R)>0 and np.min(P)>0
 def bounds(u,round):
  v=u.reshape(h,k)
  c=round(mean[:,None]*beta)
  c[:,0]=round(c[:,0]+round(v*R[:,0]).ravel())
  for j in range(2):
   x=round(v[:,g1[:,j]]*R[:,1+j]);y=round(v[:,g2[:,j]]*P)
   c[:,j+1]=round(c[:,j+1]+round(x+y).ravel())
  return c
 aa=bounds(lower,lo);bb=bounds(upper,hi)
 ii=np.arange(n);diff=lo(aa-bb[ii,orig,None])
 diff[ii,orig]=1;diff[L,H]=1
 assert diff.min()>0,diff.min()
 return slack.min(),diff.min()
slack,gap=faces()
print('dual check',slack,gap,flush=True)
# Reconstruct exact aggregate exposure of one baseline itinerary per market.
C=[F(0)]*q
ii=np.arange(n)
assert np.all(mean>0.)
base=dot(mean,beta[ii,orig])
for r in range(3):
 t,v=np.divmod(ii[orig==r],k)
 links=[(v,a['route_risk'][v,0])] if not r else [(g1[v,r-1],a['route_risk'][v,r]),(g2[v,r-1],a['transfer_risk'][v])]
 for g,w in links:
  j=t*k+g;idj=idx[j];vv=D[j]
  for d0 in range(3):
   for d1 in range(q):
    mask=idj[:,d0]==d1
    C[d1]+=dot(w[mask],vv[mask,d0])
X=solve(list(zip(*A)),C)
assert min(X)>0 and max(X[10:])<1
assert all(sum(x*y for x,y in zip(a1,X))==c1 for a1,c1 in zip(zip(*A),C))
cost=base+sum(x*y for x,y in zip(X,B))
assert cost==base+sum(x*y for x,y in zip(C,Z))
sh=np.eye(3)[orig]
for i,r,v in zip(L,H,X[10:]):sh[i,r]=float(v);sh[i,orig[i]]=float(1-v)
s=dict(shares=sh.reshape(h,k,3),u1=np.zeros(n),u2=np.zeros(n),v1=np.zeros(h),v2=np.zeros(h),u3=np.array([float(X[9])]),y=np.zeros(q),norm=np.zeros(1))
s['u2'][local]=[float(x)for x in X[:9]]
record=dict(lower=float(cost),upper=float(cost),exact=True,objective_exact=str(cost),shock=list(map(str,Z)),active_values=list(map(str,X)),inactive_route_price_slack=float(gap),inactive_local_slack=float(slack),support_sha256=sha(Path('support77.npy').read_bytes()))
save(pid,d,a,s,record)

