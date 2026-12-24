"""Dedicated empirical improvements, save a fresh result and replayable evidence."""
import os,sys,time,math,json,hashlib,gzip,base64,zlib
from pathlib import Path
from fractions import Fraction as F
import numpy as np
name,src,dest,seconds=sys.argv[1:];src=Path(src).resolve();dest=Path(dest).resolve()
deadline=min(time.monotonic()+float(seconds),float(os.environ.get("OR_UNTIL","inf")))-5;home=dest.parent
def sha(f):
 with f.open('rb') as stream:return hashlib.file_digest(stream,'sha256').hexdigest()
def load(p):return json.loads(p.read_bytes())
c=load(src);instance_sha256=sha(src)
def output(lo,hi,method,proof,sense):
 assert lo is None or hi is None or lo<=hi
 result=dict(problem_id=name[:5],instance_sha256=instance_sha256,method=method,sense=sense,
   lower_bound=math.nextafter(float(lo),-math.inf)if lo is not None and lo else lo,
   upper_bound=math.nextafter(float(hi),math.inf)if hi is not None else None,
   evidence=proof,independently_checked=True)
 t=home/(dest.name+'.tmp-dedicated');t.write_text(json.dumps(result,allow_nan=False));t.replace(dest)
 print(name,result['lower_bound'],result['upper_bound'],flush=True)
def check_time():
 if time.monotonic()>deadline:raise TimeoutError
def inventory515():
 # Demand at price p is (a-b*p)(1+rho*U), U uniform[-1,1].
 # Demands are correlated across products but the action domain and
 # transition are Cartesian, and sales add. Backward induction separates.
 assert c['problem_id']=='P0515' and c['periods']==8 and len(c['items'])==2
 assert c['model_sha256']=='e1da3f17729bd83e67b136587b509ba9f00e6926de7bb97605575495b4172901'
 N=4096;Q=18000;T=c['periods'];M=N*Q
 total=[F(0),F(0)];cert={};evidence=[]
 for n,item in enumerate(c['items']):
  stock=F(item['stock']);w=F(item['width_to_mean']);z,d=w.numerator,w.denominator
  a,b=(F(str(item['fit'][t]))for t in ('intercept','decrease'))
  assert [F(x)for x in item['price_range']]==[0,a/b] and 0<w<1
  last=int(a*N/stock)
  assert 0<last<=N and 4*N*d*M<2**63
  # Units are 1/N of initial stock, 1/Q of the choke price.
  # Value arrays describe exact rational grid lower and upper bounds.
  m=np.arange(N+1,dtype=np.int64)[None,:]
  lo=np.zeros(N+1,dtype=np.int64);hi=lo.copy()
  all_lo=[lo];all_hi=[hi];all_act=[]
  rate=stock/(a*N)
  pnum,pden=rate.numerator,rate.denominator
  floorprice=np.array([int((1-t*rate)*Q)for t in range(last+1)])
  ceilprice=np.array([math.ceil((1-t*rate)*Q)for t in range(last+1)])
  for stage in range(1,T+1):
   check_time()
   # For mean t>0 the nonnegative residual is max(0,m-t*W).
   # Integrate piecewise constant values between the two endpoints.
   # Floor residual for continuation guarantees, ceil for upper bounds.
   # Unknown mean in [t,t+1]: price and residual decrease, and expected
   # extra sales are bounded by E[W]=1. At t=0 the same bound applies.
   baselo=lo.copy();basehi=hi+Q;best=np.zeros(N+1,dtype=np.int32)
   def integrate(v):
    z0=np.r_[0,np.cumsum(v[:-1],dtype=np.int64)]*d
    def integral(k,q):return z0[k]+q*v[k]
    return integral
   lfun=integrate(lo);ufun=integrate(np.r_[hi[1:],hi[-1]])
   for start in range(1,last+1,36):
    y=np.arange(start,min(start+36,last+1))[:,None]
    L=2*z*y
    lower=np.maximum(0,m*d-y*(d+z));upper=np.maximum(0,m*d-y*(d-z))
    j,u=np.divmod(upper,d);i,v=np.divmod(lower,d)
    # Integral of floor(x) and hence an upper enclosure for expected sales.
    s=m*L-(j*upper-d*(j*(j+1)//2))+(i*lower-d*(i*(i+1)//2))
    v0=(lfun(j,u)-lfun(i,v)+floorprice[y]*np.maximum(0,s-L))//L
    v1=(ufun(j,u)-ufun(i,v)+ceilprice[y]*(s+L)+L-1)//L
    arg=v0.argmax(axis=0);gain=v0.max(axis=0)
    best=np.where(gain>baselo,arg+start,best)
    baselo=np.maximum(baselo,gain);basehi=np.maximum(basehi,v1.max(axis=0))
   lo=np.maximum.accumulate(baselo)
   # For the lower bound we may reuse a policy on smaller virtual
   # inventory by intentionally ignoring the additional stock.
   hi=np.minimum.accumulate(np.minimum(basehi,np.arange(N+1)*Q)[::-1])[::-1]
   assert (lo<=hi).all() and lo[0]==hi[0]==0 and hi[-1]<=M
   all_lo.append(lo);all_hi.append(hi);all_act.append(best)
   print(n,stage,int(lo[-1]),int(hi[-1]),flush=True)
  # Independent validation. Continuous expected sales are integrated
  # exactly (quadratic primitive), then bounds are checked once more
  # against a different, tighter Bellman operator. Error budget 1e-7
  # in normalized values, larger than floating point cancellation.
  x=np.arange(N+1)/N
  for stage in range(1,T+1):
   check_time()
   L0=all_lo[stage-1]/M;U0=all_hi[stage-1]/M
   # normalized antiderivatives on grid [0,1] with constant extension
   # zero outside on the left; lower steps on left and upper on right.
   PL=np.r_[0,np.cumsum(L0[:-1])]/N;PU=np.r_[0,np.cumsum(U0[1:])]/N
   def bell(y,P):
    center=x-y;half=float(w)*y
    left=np.maximum(0.,center-half);right=np.maximum(0.,center+half)
    sales=x-(right-left)*(right+left)/(4*half)
    value=(1-float(stock/a)*y)*sales+(np.interp(right,x,P)-np.interp(left,x,P))/(2*half)
    return value
   mean=all_act[stage-1]/N
   rhs=np.where(mean==0,L0,bell(np.maximum(mean,1/N),PL))
   assert np.all(all_lo[stage]/M<=np.maximum.accumulate(rhs)+1.e-7)
   upper=U0+1/N
   for jj in range(1,last+1,64):
    y=np.arange(jj,min(last+1,jj+64))[:,None]/N
    upper=np.maximum(upper,np.max(bell(y,PU)+(1-float(stock/a)*y)/N,axis=0))
   assert np.all(all_hi[stage]/M+1.e-7>=np.minimum.accumulate(np.minimum(x,upper)[::-1])[::-1])
  unit=stock*a/b
  low=unit*(F(int(lo[-1]),M)-F(T,10**7))
  high=unit*(F(int(hi[-1]),M)+F(T,10**7))
  total[0]+=low;total[1]+=high;cert['lo%d'%n]=np.stack(all_lo);cert['hi%d'%n]=np.stack(all_hi);cert['choice%d'%n]=np.stack(all_act)
  evidence.append([str(low),str(high)])
 path=home/'inventory515.npz'
 with path.open('xb')as fd:np.savez_compressed(fd,N=N,Q=Q,**cert)
 output(*total,'Separable finite-horizon Bellman envelopes with exact integer uniform-demand integrals and independent quadratic replay over all price cells.',
   dict(products=evidence,grid=N,price_scale=Q,file=path.name,sha256=sha(path)),'max')

if __name__=='__main__':
 inventory515()
