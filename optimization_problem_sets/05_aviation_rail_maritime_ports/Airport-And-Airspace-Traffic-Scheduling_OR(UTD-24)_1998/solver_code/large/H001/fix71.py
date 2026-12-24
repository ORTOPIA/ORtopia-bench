from air71 import *
def windows(a,z,scale,limit):
 P=np.r_[0,z.cumsum()]
 ts=np.arange(W)[None,:]
 prices=np.zeros((2*n,4,W),np.int64)
 prices[:,0]=z[starts[:,0,None]+ts]+(G-C)[:,None]*ts
 prices[:,0]=z[starts[:,0,None]+ts]+(G-C)[:,None]*ts*scale
 prices[:,3]=z[starts[:,3,None]+ts]+C[:,None]*ts*scale
 for j in [1,2]:
  prices[:,j]-=P[starts[:,j,None]+ts]
  prices[:,j+1]+=P[starts[:,j,None]+(base[:,j+1]-base[:,j])[:,None]+ts]
 prices=prices.reshape(n,8,W)
 cost=prices.copy();back=prices.copy()
 for j in range(1,8):
  m=np.minimum.accumulate(cost[:,j-1],axis=1)
  if j==4:
   t=np.arange(W)+offset[:,None];m=np.where(t<0,10**15,np.take_along_axis(m,np.clip(t,0,W-1),axis=1))
  cost[:,j]+=m
 for j in reversed(range(7)):
  m=np.minimum.accumulate(back[:,j+1,::-1],axis=1)[:,::-1]
  if j==3:
   t=np.arange(W)-offset[:,None];m=np.where(t>=W,10**15,np.take_along_axis(m,np.clip(t,0,W-1),axis=1))
  back[:,j]+=m
 V=cost[:,-1].min(axis=1)
 lo=V.sum()-cap@z
 print('lower',lo/scale,'max diff',limit-lo/scale)
 ok=cost+back-prices-V[:,None,None] <= limit*scale-lo
 return np.argmax(ok,axis=2).reshape(-1,4),W-1-np.argmax(ok[:,:,::-1],axis=2).reshape(-1,4)
q=np.load(OUT/'lp71.npz');z=q['z'];S=q['S'].item()
lo,hi=windows(a,z,S,10993)
print('window width',np.diff(np.stack([lo,hi]),axis=0).sum())
class capmat:
 def parse(self,env,M,c,s,b,k):
  self.Params=self;self.M=M;self.c=c;self.rhs=b
  return self
h=capmat();mod.csc_model=h.parse;model,_,decode=mod.build(None,d,a)
l=np.arange(W-1)>=lo[:,:,None];u=np.arange(W-1)>=hi[:,:,None]
y0=u.ravel()*1.;free=(l&~u).ravel()
from scipy import sparse
B=h.M[:,free];b=h.rhs-h.M@y0
ubx=np.maximum(0,B.data)
ok=np.array(B.maximum(0).sum(axis=1)).ravel()>b
B=B[ok];b=b[ok];c=h.c[free]
print(B.shape,B.nnz)
env=gp.Env(empty=True);env.setParam('OutputFlag',0);env.start()
m=gp.Model(env=env);m.Params.Threads=1;m.Params.OutputFlag=1;m.Params.Method=1;m.Params.MIPGap=0.;m.Params.TimeLimit=280;m.Params.MIPFocus=2
x=m.addMVar(len(c),vtype='B',obj=c)
m.addMConstr(B,x,'<',b)
m.ObjCon=float(h.ObjCon+h.c@y0)
ms=np.load(OUT/'air71sol.npz')['times']-base
x.start=(np.arange(W-1)>=ms[:,:,None]).ravel()[free].astype(float)
m.optimize()
if m.SolCount:
 y0[free]=x.X;sol=decode(y0)
 print(mod.verify(d,a,sol));np.savez(OUT/'fixedsol.npz',**sol)
print('final bound',m.ObjBound)
assert m.Status==gp.GRB.OPTIMAL and m.ObjBound==m.ObjVal
assert mod.verify(d,a,sol)['passed']
