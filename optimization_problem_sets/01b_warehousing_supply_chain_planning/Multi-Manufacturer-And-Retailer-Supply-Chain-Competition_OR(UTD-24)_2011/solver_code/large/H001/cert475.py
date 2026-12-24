from probe475 import *
from fractions import Fraction as Q
assert den==1024 and all(market.checks().values())
assert np.max(e.sum(0))<D.min()
op=np.bincount(I.ravel(),weights=e.ravel())
assert op.max()<D.min()
S=1<<42
assert max(b)<13000 and max(D)<12000 and e.min()>=0 and D.min()>4000
p0=int(round(float(np.load(here/'market475.npy')[0])*S));lo=p0-2048;hi=p0+2048
# price p in [lo/S,hi/S], q scaled by S. A single outward tube for the active-set test.
@njit
def box(rl,rh,D,e,I):
 lower=np.zeros(len(D),np.int64);upper=np.maximum(0,(rh+D-1)//D)
 for it in range(30):
  changes=0
  for i in range(len(D)):
   x=rl[i];y=rh[i]
   for k in range(4):
    x-=e[k,i]*upper[I[k,i]];y-=e[k,i]*lower[I[k,i]]
   L=max(0,x//D[i]);H=max(0,(y+D[i]-1)//D[i])
   if L>lower[i]:lower[i]=L;changes+=1
   if H<upper[i]:upper[i]=H;changes+=1
  if changes==0:break
 return lower,upper
def evalp(l,h):return box(b*S-den*h,b*S-den*l,D,e,I)
L,H=evalp(lo,hi)
u=b*S-den*hi;v=b*S-den*lo
for k in range(4):
 u-=e[k]*H[I[k]];v-=e[k]*L[I[k]]
live=u>0
assert ((u>0)|(v<0)).all()
assert (H>=L).all() and (L>=0).all()
# slope magnitudes of the unique affine response on this price interval
rhs=live.astype('i8')*den*S
ll,hh=box(rhs,rhs,D,e,I);assert (ll[live]>0).all() and not hh[~live].any()
sm=lambda w:sum(map(int,w))
hlo,hhi=sm(ll),sm(hh)
cost=[int(x)*(S//m.PRICE)for x in market.cost]
assert all(z<lo or z>hi for z in cost)
L0,H0=evalp(lo,lo);L1,H1=evalp(hi,hi)
assert sm(L0)*S>hhi*sum(max(0,lo-z)for z in cost)
assert sm(H1)*S<hlo*sum(max(0,hi-z)for z in cost)
# For direction + the residual gain is bounded by sum (delta-r_i)_+ / d_i.
# For direction - the relevant indices are those inactive on the root interval.
# Use geometric integer bins in PRICE ticks 2^-42 and slope upper envelopes.
proof=[];flags=[]
for side in [-1,1]:
 mask=live if side>0 else ~live
 z=((u if side>0 else -v)[mask]//den)
 w=(den*(1<<24)+D[mask]-1)//D[mask]
 end=int(market.cap)*(S//m.PRICE)-lo if side>0 else hi-min(cost)
 gmin=int(z.min());a0=gmin;top=Q(0);ratios=[]
 assert gmin>0
 order=np.argsort(z);x=z[order];weights=w[order];pref=np.r_[0,np.cumsum(weights,dtype=np.int64)]
 profit=0;num=0
 while a0<end:
  b0=min(end,a0*103//100+1);num+=1
  active=int(np.searchsorted(x,b0,side='left'))
  profit+=(b0-a0)*int(pref[active])
  # integral upper on slope deficit using right endpoints. inequality at every point of [a0,b0].
  margin=hi-min(cost)+(b0 if side==1 else -a0)
  ratio=Q(margin*profit*S,(1<<24)*hlo*a0*a0)
  assert ratio<1,(side,a0,b0,float(ratio))
  top=max(top,ratio);a0=b0
 proof.append(dict(direction=side,max_ratio=float(top),bins=num,min_tick=gmin,max_tick=end))
print(proof,lo/S,hi/S,hlo/S,hhi/S)
# Feasible exact outputs are uniquely defined by the root and the affine response.
save(pid,d,a,None,dict(lower=0,upper=0,proved=True,price_ticks=[lo,hi],slope_ticks=[hlo,hhi],scale=S,active=int(live.sum()),active_sha=sha(live.tobytes()),caps=proof,cost_ticks=cost,solution='Unique local clearing root Q(p)=H sum_m (p-c_m)_+, with outputs H(p-c_m)_+. H is the aggregate demand slope magnitude on the indicated fixed active set.'))
