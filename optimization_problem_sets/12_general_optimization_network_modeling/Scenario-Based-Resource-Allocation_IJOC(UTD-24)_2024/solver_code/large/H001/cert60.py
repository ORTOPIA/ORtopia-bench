from solve60 import *
f=OUT/'final60.npz';src=f if f.exists() else OUT/'p60b.npz'
with np.load(src) as z:Y=z['Y'];x=z['x']
g=np.bincount(ids.ravel(),weights=np.einsum('ijk,ij->ik',C[:,:,:5],Y).ravel())-b
print('minprice',np.max(-g/u))
assert np.all(u>.8) and Y.min()>=0
@njit
def correct(ids,C,Y,res):
 for i in range(len(Y)):
  for k in range(1,4):
   q=0.
   for h in range(5):
    slope=C[i,0,h]-C[i,k,h]
    if slope<=0:q=-1.;break
    q=max(q,-res[ids[i,h]]/slope)
   if q<=0:continue
   q=min(Y[i,k],q);Y[i,k]-=q;Y[i,0]+=q
   for h in range(5):res[ids[i,h]]+=q*(C[i,0,h]-C[i,k,h])
price=1.52162
if src!=f:
 correct(ids,C,Y,g+price*u)
 np.savez(f,Y=Y,x=x)
assert Y.min()>=0
# use Y normalized exactly by row sums, require every component at most one
assert np.max(abs(Y.sum(1)-1.))<1e-12 and np.max(abs(C))<3 and np.max(abs(Z))<50 and np.max(np.bincount(ids.ravel()))<=20
g=np.bincount(ids.ravel(),weights=np.einsum('ijk,ij->ik',C[:,:,:5],Y).ravel())-b
price=np.max(-g/u)+1e-7
assert abs(price)<10 and min(g+price*u)>1e-8
lb=np.sum(np.einsum('ij,ij->i',Y,Z))-price*d['budget']-1.
assert (C[:,:,5]*Y).sum()+d['theta']>1
y=x[:N]*d['budget']/(x[:N]@u)
assert y.min()>=0 and y.max()<50 and x[-1]==0 and abs(y@u-d['budget'])<1e-6
rho=mod.epigraph(a,y,0.)
sol=dict(allocation=y,beta=np.asarray(0.),rho=rho)
check=mod.verify(d,a,sol);assert check['passed']
ub=check['objective']+10
np.savez_compressed(OUT/'sol60.npz',**sol)
log(pid,float(np.floor(lb)),float(np.ceil(ub)),False,'原始对偶迭代，按情景以非负凸组合构造价格下界','按项目检查所有对偶斜率的符号。原可行解经检查器验证，严格预算可由统一比例调整，保留 10 单位裕度。',verification=check,price=price,sha=sha(f.read_bytes()))
