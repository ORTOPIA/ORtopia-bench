from transport24 import *
import math
pid='P0024'
seed=np.load('basis24.npz');support=seed['support'];active=seed['active'];rows=seed['rows']
assert np.array_equal(rows,[2,7,9,11,24,26,27,30,31,32,33,35,36,61,69,71])
def solve(M,b):
 L=[list(x)+[y]for x,y in zip(M,b)]
 for j in range(len(L)):
  i=next(i for i in range(j,len(L))if L[i][j])
  L[j],L[i]=L[i],L[j]
  r=L[j][j];L[j]=[x/r for x in L[j]]
  for i in range(len(L)):
   if i==j:continue
   m=L[i][j];L[i]=[x-m*y for x,y in zip(L[i],L[j])]
 return [r[-1]for r in L]
population=a['population'];G=10**6;T0=F(int(population.sum())*28,G)
M=[list(map(F,t))for t in A[rows]];B=[F(float(rhs[r]))if not 54<=r<70 else -F(a['stock'][r-54])/T0 for r in rows]
X=solve(M,B)
assert X[:2]==[5,20] and all(0<=x<=y and T0*x<=F(st) for x,y,st in zip(X,a['upper'],a['stock']))
dot=lambda a,x:sum((F(int(t)) if isinstance(t,np.integer) else F(t))*v for t,v in zip(a,x))
assert all(dot(r,X)>=F(y)for r,y in zip(a['nutrition'],a['requirements']))
assert all(F(l)<=dot(r,X)<=F(u) for r,l,u in zip(cats,a['category_lower'],a['category_upper']))
pred=F(d['intercept'])+sum(F(x)*max(0,dot(r,X)+F(float(b0)))for x,r,b0 in zip(a['readout'],a['hinge_weights'],a['hinge_bias']))
assert pred>=F(d['threshold'])
print('basket',list(map(float,X)),len([x for x in X if x>0]))
pos=[i for i,x in enumerate(X)if x>0]
assert np.array_equal(np.any(support,axis=1),np.tile([x>0 for x in X],(Q,1)))
assert np.all(support.sum(axis=(1,2))==active.sum(axis=1)+len(pos))
S=1<<50
def scale(y):
 assert np.all(y*S==np.floor(y*S)) and np.max(y*S)<2**60
 return (y*S).astype('i8')
price=scale(a['tariff'])+np.vstack([np.zeros((1,K),dtype='i8'),scale(a['feeder_price'])])[a['origin']]
assert np.min(price)>=0 and np.max(price)<200*S
@njit
def directed_graph(sup,act,C):
 N=len(act);P=np.full((N,3),-1,np.int64);seq=np.full((N,3),-1,np.int8)
 pick=np.full_like(seq,-1);source=np.full((N,K),-1,np.int8)
 for i in range(N):
  cnt=0
  for e in range(3):
   if not act[i,e]:P[i,e]=0;seq[i,cnt]=e;cnt+=1
  j=0
  while j<cnt:
   e=seq[i,j];j+=1
   for l in range(K):
    if sup[i,e,l] and source[i,l]<0:
     source[i,l]=e
     for r in range(3):
      if sup[i,r,l] and r!=e:
       assert P[i,r]==-1 and cnt<3 and act[i,r]
       P[i,r]=P[i,e]+C[i,e,l]-C[i,r,l]
       assert P[i,r]>0
       pick[i,r]=l;seq[i,cnt]=r;cnt+=1
  assert cnt==3
  for l in range(K):
   r=source[i,l]
   if r>=0:
    assert min(C[i,0,l]+P[i,0],C[i,1,l]+P[i,1],C[i,2,l]+P[i,2])==C[i,r,l]+P[i,r]
 return P,seq,pick,source
P,seq,pick,source=directed_graph(support,active,price)
assert np.all((P>0)==active)
V=(price+P[:,:,None]).min(1)
Gvec=[F(v)*T0+F(sum(int(q)*int(y)*28 for q,y in zip(population,V[:,l])),S*G)for l,v in enumerate(a['supplier_price'])]
dual=solve(zip(*M),Gvec)
print('dual',list(map(float,dual)))
assert min(dual)>=0 and dot(Gvec,X)==dot(B,dual)
den=math.lcm(*[x.denominator*G for x in X],1<<55)
caps=a['capacity']
assert np.min(caps)>1 and np.all(caps*(1<<55)==np.floor(caps*(1<<55))) and caps.max()<128
caps=(caps*(1<<55)).astype('i8')
factor=den//(1<<55)
vol=[int(x*28*den/G)for x in X]
assert all(q==x*28*den/G for q,x in zip(vol,X))
flow=np.zeros((Q,3,16));feed=[[0]*16 for _ in range(d['hubs'])]
shipping=0;capcharge=0
for i in range(Q):
 req=[int(population[i])*z for z in vol];local=[0]*3
 for r in seq[i,::-1]:
  room=int(caps[i,r])*factor
  for j in pos:
   if source[i,j]==r:
    val=req[j];assert val>0 and support[i,r,j]
    flow[i,r,j]=val/den;room-=val;shipping+=val*int(price[i,r,j])
    if r:feed[a['origin'][i,r]-1][j]+=val
  assert room>=0
  if active[i,r]:
   j=pick[i,r];assert j>=0 and req[j]>room>0
   flow[i,r,j]=room/den;req[j]-=room;shipping+=room*int(price[i,r,j])
   if r:feed[a['origin'][i,r]-1][j]+=room
   capcharge+=int(P[i,r])*int(caps[i,r])*factor
assert all(sum(row)<=F(v)*den for row,v in zip(feed,a['feeder_capacity']))
objective=F(shipping,den*S)+T0*dot(a['supplier_price'],X)
assert objective==dot(B,dual)-F(capcharge,den*S)
sol=dict(flow=flow,basket=np.array(list(map(float,X))),feed=np.array([[y/den for y in row]for row in feed]))
save(pid,d,a,sol,dict(lower=float(objective),upper=float(objective),exact=True,objective_exact=str(objective),basket_exact=list(map(str,X)),multiplier_exact=list(map(str,dual)),basis_sha256=sha(Path('basis24.npz').read_bytes())))

