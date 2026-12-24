"""Full-horizon convex tracking certificate for P0482. No control is fixed.
z_i=sum_{j<i} p_j, p=Delta z, v=16 Delta^2 z, u=256 Delta^3 z.
For zero initial p,v, z0=z1=z2=0, all later z are free.
The signed sliding residual E[t] is (23,-47-23/32,24+24/32)
times z[t:t+3] plus the known input term. E[T] is zero.
Full norm arguments are position error plus half speed error, and twice
speed error. Range projection uses the banded normal equations, but
only the independently reconstructed dual and replayed controls enter
the resulting bounds.
"""
import os,sys,time,hashlib,json,math
import numpy as np
from pathlib import Path as P
from numba import njit
from scipy.linalg import cholesky_banded,cho_solve_banded
if 'OR_ROOT'in os.environ:sys.path.insert(0,str(P(os.environ['OR_ROOT'])/'hard'))
import string482 as sm
@njit
def triangular(L,w):
 n=len(w)
 w[0]/=L[0,0]
 w[1]=(w[1]-L[1,0]*w[0])/L[0,1]
 w[2]=(w[2]-L[1,1]*w[1]-L[2,0]*w[0])/L[0,2]
 for j in range(3,n):w[j]=(w[j]-L[1,j-1]*w[j-1]-L[2,j-2]*w[j-2]-L[3,j-3]*w[j-3])/L[0,j]
 w[-1]/=L[0,-1]
 w[-2]=(w[-2]-L[1,-2]*w[-1])/L[0,-2]
 w[-3]=(w[-3]-L[1,-3]*w[-2]-L[2,-3]*w[-1])/L[0,-3]
 for j in range(n-4,-1,-1):w[j]=(w[j]-L[1,j]*w[j+1]-L[2,j]*w[j+2]-L[3,j]*w[j+3])/L[0,j]
@njit
def iterate(B,D,L,resp,term,C,rhos,relax,nit):
 T=len(B)-1
 q=np.zeros(T+3);s,u=C
 for step in range(nit):
  rho=rhos[step];q.fill(0.)
  for j in range(T):
   a=(D[j,0]-D[j,4]-B[j,0])*s
   b=(D[j,1]-D[j,5])*u*256.
   c=D[j,2]-D[j,6]-B[j,1];d=D[j,3]-D[j,7]-B[j,2]
   q[j]+=23*a-b+7*c+32*d
   q[j+1]+=-47.71875*a+3*b-15*c-64*d
   q[j+2]+=24.75*a-3*b+8*c+32*d
   q[j+3]+=b
   dv=16.*(D[j,8]-D[j,9])
   q[j+1]+=dv;q[j+2]-=2*dv;q[j+3]+=dv
  q[:3]=0.
  triangular(L,q[3:])
  err=23*q[T]-47.71875*q[T+1]+24.75*q[T+2]+term
  for j in range(T):q[j+3]-=err*resp[j]
  for j in range(T):
   a,b,c,d=q[j],q[j+1],q[j+2],q[j+3]
   velocity=16.*(b-2*c+d)
   t=relax*velocity+(1-relax)*D[j,8]+D[j,9]
   D[j,8]=min(.499995,max(-.499995,t));D[j,9]=t-D[j,8]
   g=s*(23*a-47.71875*b+24.75*c)+B[j,0]
   h=256*u*(d-3*c+3*b-a)
   x=7*a-15*b+8*c+B[j,1]
   y=32*(a-2*b+c)+B[j,2]
   g=relax*g+(1-relax)*D[j,0]+D[j,4]
   h=relax*h+(1-relax)*D[j,1]+D[j,5]
   x=relax*x+(1-relax)*D[j,2]+D[j,6]
   y=relax*y+(1-relax)*D[j,3]+D[j,7]
   t=min(.5/(s*rho),max(-.5/(s*rho),g))
   v=min(.125/(u*rho),max(-.125/(u*rho),h))
   scale=1/max(1.,rho*math.sqrt(x*x+y*y))
   D[j,0]=g-t;D[j,4]=t
   D[j,1]=max(-u*.99998,min(u*.99998,h-v));D[j,5]=h-D[j,1]
   D[j,2]=x*(1-scale);D[j,6]=x*scale
   D[j,3]=y*(1-scale);D[j,7]=y*scale
 return q
def init(d,a,s,u):
 p,v,f=sm.forecasts(d,a);T=len(p)-1
 cp=(p[:,0]+p[:,1])/sm.E;up=.75*f/(32*sm.E)
 term=a['history256'][0]/256-cp-np.cumsum(cp)/32-up
 B=np.stack([term*s,-(p[:,2]/32768+.5*v[:,2]/2048),-v[:,2]/1024],1)
 M=np.array([[23*s,-47.71875*s,24.75*s,0],[-256*u,768*u,-768*u,256*u],[7,-15,8,0],[32,-64,32,0],[0,16,-32,16]])
 A=M.T@M
 band=np.zeros((4,T))
 for i in range(4):
  for j in range(i,4):
   band[j-i,:T-3+i]+=A[i,j]
 L=cholesky_banded(band,lower=True)
 e=np.zeros(T);e[-3:]=[23,-47.71875,24.75]
 resp=cho_solve_banded((L,True),e)
 resp/=resp@e
 return B,np.ascontiguousarray(L),resp,term[-1]
# Each price is an integer multiple of 2^-34. Choose the sliding
# multipliers by exact backward division with rounding. The inverse
# filter has two positive roots <1, hence nonnegative impulse response
# and l1 norm 1/(792-1527+736)=1 for the scaled filter.
# The exact real correction is therefore at most max |residual|.
LPRICE=2**34
@njit
def recover(raw,s0):
 n=len(raw)
 b=np.zeros(n+3,np.int64);W=np.zeros(n+1,np.int64)
 W[0]=s0
 e=0
 for j in range(n-1,-1,-1):
  u,x,y,d=raw[j]
  b[j]  +=32*(-256*u+7*x+32*y)
  b[j+1]+=32*(768*u-15*x-64*y+16*d)
  b[j+2]+=32*(-768*u+8*x+32*y-32*d)
  b[j+3]+=32*(256*u+16*d)
  z=(396-b[j+3])//792
  e=max(e,abs(792*z+b[j+3]))
  W[j+1]=z
  b[j+2]-=1527*z;b[j+1]+=736*z
 return W,e
def verifydual(B,raw,s0):
 assert np.max(abs(raw))<=1000*LPRICE and len(raw)+1==len(B)
 W,e=recover(raw,s0)
 assert e<=396 and W.dtype==np.int64 and np.max(abs(W))<=1000*LPRICE
 # Check every column of the exact integer adjoint, excluding fixed z0,z1,z2.
 n=len(raw)
 r=np.zeros(n+3,dtype='i8')
 u,x,y,v=raw.T
 for j,part in enumerate((-256*u+7*x+32*y,768*u-15*x-64*y+16*v,-768*u+8*x+32*y-32*v,256*u+16*v)):
  r[j:j+n]+=part*32
 for j,k in enumerate((736,-1527,792)):r[j:j+n+1]+=k*W
 assert abs(r[3:]).max()<=e
 u,x,y,v=[a/LPRICE for a in (u,x,y,v)]
 corr=e/LPRICE
 # Unbounded sliding-price endpoint at t=T enforces only the terminal
 # equality. Other prices use support functions of [-1,1],[-.5,.5],
 # the Euclidean unit ball, and the sliding interval [-.5,.5].
 scale=max(1.,2*(abs(W[:-1]).max()/LPRICE+corr),np.hypot(x,y).max())+1.e-11
 def add(x):return float(np.sum(x,dtype=np.longdouble))
 pay=add(B[:,0]*(W/LPRICE))-corr*add(abs(B[:,0]))+add(B[:-1,1]*x)+add(B[:-1,2]*y)
 pay-=add(np.maximum(0.,abs(u)-.125))+.5*add(abs(v))
 # Each dot product term has magnitude <= 1e6. Pairwise sums and
 # conversion to binary64 are covered by a 0.05 deduction.
 assert np.max(abs(B))<1000
 return (pay-.05)/scale
def price(Y):
 raw=np.rint(Y[:,[1,2,3,5]]*np.array([.25,1.,1.,1.])*LPRICE).astype('i8')
 return raw,int(round(Y[0,0]*LPRICE))
def primal(q,term,d,a):
 # Make the terminal condition exact in dyadic ticks.
 tick=2**36
 assert np.max(abs(q))<8.e4
 Q=np.rint(q*tick).astype('i8')
 i,j,k=[int(z)for z in Q[-3:]]
 assert int(32*tick*term)==32*tick*term
 val=-(736*i-1527*j+792*k+int(32*tick*term))
 def seq():
  for x in range(-99,100):
   for y in range(-99,100):
    rem=val-736*x+1527*y
    if rem%792==0:yield (x,y,rem//792)
 z=min(seq(),key=lambda v:sum(abs(x) for x in v))
 Q[-3:]+=z
 assert 736*int(Q[-3])-1527*int(Q[-2])+792*int(Q[-1])+int(32*tick*term)==0
 return Q
def check(Q,d,a):
 assert not Q[:3].any()
 u=np.diff(Q,n=3)*256/(2**36)
 sol=dict(controls=u)
 v=sm.verify(d,a,sol)
 if v['passed'] and v['maximum_violation']==0.:return float(v['objective'])+.0001
 return math.inf
def main(n,src,dst,limit):
 assert n=='P0482-large'
 src=P(src);dst=P(dst)
 sig=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
 digest=[sig(src),sig(src.with_name('data.npz'))]
 assert digest==['3f3100318d4e5ee851f3fc0725c86d7c8c2599f2dcdfae279f9d55fbe62e78dc','c60ea66bdef380f6dbe76ce2ffa596a870465223ff7c562ff16b553d0864e520']
 d=json.loads(src.read_bytes());a=dict(np.load(src.with_name('data.npz'),allow_pickle=False))
 T=d['stages'];s=1.;u=.25;rho=8.
 assert sm.tube(d,a)[1:]==(1.,2.,.5)
 B,L,resp,term=init(d,a,s,u)
 D=np.zeros((T,10));lower=-np.inf;upper=np.inf
 smy=np.zeros((T,6));start=time.time()
 lo=None;hi=None
 for i in range(1,33):
  if time.time()-start>float(limit)-155:break
  q=iterate(B,D,L,resp,term,(s,u),np.full(100,rho),1.65,100)
  smy*=.76;smy+=D[:,4:]*(.24*rho)
  if i>=3:
   for y in [smy/(1.-.76**i),D[:,4:]*rho]:
    raw,h=price(y)
    lb=verifydual(B,raw,h)
    if lb>lower:lower=lb;lo=(raw,h)
   Q=primal(q,term,d,a);ub=check(Q,d,a)
   if ub<upper:upper=ub;hi=Q
   print('steps',i*100,lower,upper,'sec',round(time.time()-start,2),flush=True)
   if hi is not None and lower>=upper*.999:break
 assert upper<np.inf and 0<lower<=upper
 path=dst.with_name('track_evidence.npz')
 np.savez(path,trajectory=hi,prices=lo[0],initial=lo[1])
 with np.load(path,allow_pickle=False) as z:
  u_verify=check(z['trajectory'],d,a)
  l_verify=verifydual(B,z['prices'],int(z['initial']))
  assert (upper,lower)==(u_verify,l_verify)
 dst.write_text(json.dumps(dict(problem_id='P0482',instance_sha256=digest[0],inputs=digest,lower_bound=lower,upper_bound=upper,independently_checked=True,replay=True,sense='min',method='All horizons dyadic feasible trajectory, full tracking norm support and backward dual filter with certified residual',evidence=dict(file=path.name,sha256=sig(path),steps=i*100))))
if __name__=='__main__':main(*sys.argv[1:5])

