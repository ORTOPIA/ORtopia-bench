import numpy as np, math, time, json, hashlib, os, sys
from pathlib import Path as P
K=.46; c=.18; W=.07
def H(t):
 return .01-1.6*t+.9*np.maximum(-t-1/3,0)+1.82*np.maximum(t,0)+.35*np.maximum(t-4/3,0)
def fp(t):
 return .01*t-.8*t*t-.45*np.minimum(t+1/3,0)**2+.91*np.maximum(t,0)**2+.175*np.maximum(t-4/3,0)**2
def calc(Y,V,S,F):
 h=1/S;N=len(Y)-1
 z=np.diff(V)*S
 cum=np.r_[0,np.cumsum((V[:-1]+V[1:])*(h*.5))]
 def integral(x):
  f=np.clip((x-Y[0])*S,0.,N)
  i=np.minimum(f.astype(np.int64),N-1); dx=(f-i)*h
  return cum[i]+dx*(V[i]+.5*z[i]*dx)-fp(x)
 return sum(w*(integral(F-m+.07)-integral(F-m-.07)) for w,m in ((3,-.09),(5,0),(3,.09)))/1.54
def gain(p):
 D=1.1-.3*p-.45*p*p
 return (p-c)*D,D
def train(S=1000,A=240):
 Y=np.arange(-S,S*4+1)/S;P0=np.arange(A+1)/A
 r,d=gain(P0)
 # all E[V-H] at a fixed net stock. Lookback is at least 0.19.
 def step(g):
  V=np.zeros_like(Y);price=np.zeros_like(Y)
  width=int(.18*S)
  for q in range(S,len(Y),width):
   T=Y[q:q+width]
   t=T[:,None]-d
   grid=np.arange(q-S-int(1.13*S),q-S+len(T)-int(.32*S))/S
   val=np.interp(t,grid,calc(Y,V,S,grid))+r
   V[q:q+width]=np.maximum(0.,val.max(1)-g)
   price[q:q+width]=P0[val.argmax(1)]
  return V,price
 lo=0.;hi=.3
 for i in range(27):
  g=(lo+hi)/2
  V,price=step(g)
  if V.max()>K:lo=g
  else:hi=g
 print('training',g,V.max(),Y[np.argmax(V)],np.max(abs(np.diff(V)*S)),flush=True)
 return Y,V,price
from fractions import Fraction as F
HORIZ=1000037
S=3000;A=1000;U=300000000
# g is the per-period average. With v(x)=.18*x+w(x), Bellman residual
# is R(p)+E[(w-h)(y-D(p)-noise)] - w(x) -.46*[y>x].
# w is continuous, piecewise linear, zero outside [-1,4].
def grid(w):
 assert w.dtype==np.int64 and w.shape==(5*S+1,) and w[0]==w[-1]==0
 assert w.min()==0 and w.max()<=U*47//100 and abs(np.diff(w)).max()*S<=2*U
 # |(w-h)'|<=4.5. Each uniform convolution has derivative Lipschitz
 # constant <= 9/.14<65. Mixtures preserve it. The price second
 # derivative bound is 65*1.2^2+4.5*.9+3.3<102.
 # Integrate the affine spline by exact trapezoids. Even the largest
 # intermediate numerator is below 9*U*2*420*11*20000 < 2^63.
 I=np.arange(-3*S,5*S+1,dtype='i8')
 t=I*(U//S)
 cost=U//100-160*(t//100)+90*(np.maximum(-t-U//3,0)//100)+182*(np.maximum(t,0)//100)+35*(np.maximum(t-4*U//3,0)//100)
 val=-cost;val[2*S:7*S+1]+=w
 assert np.max(abs(val))<9*U
 C=np.r_[0,np.cumsum(val[1:]+val[:-1])]
 J=np.arange(-5*S//2,4*S+1,dtype='i8')
 tot=np.zeros(J.size,dtype='i8')
 for i,m in [(-270,3),(0,5),(270,3)]:
  z=J+3*S-i
  tot+=m*(C[z+210]-C[z-210])
 R=[];offset=[];rem=[]
 for i in range(A+1):
  p=F(i,A);d=F(11,10)-F(3,10)*p-F(9,20)*p*p
  R.append(math.floor(U*d*(p-F(9,50))))
  u=-d*S;off=math.floor(u);wt=(u-off)*20000
  assert wt.denominator==1
  rem.append(int(wt));offset.append(off)
 R,offset,rem=[np.asarray(x,dtype='i8') for x in (R,offset,rem)]
 for left in range(0,len(w),160):
  rows=np.arange(left,min(left+161,len(w)))
  ix=rows[:,None]+3*S//2+offset
  assert ix.min()>=0 and ix.max()+1<len(J)
  fees=(tot[ix]*(20000-rem)+tot[ix+1]*rem)//(20000*2*420*11)
  yield rows,fees+R
def policy(w):
 cand=np.empty(len(w),dtype='i8')
 prices=cand.copy()
 joint=[];idx=[]
 for rows,t in grid(w):
  cand[rows]=t.max(1);prices[rows]=t.argmax(1)
  u=t-w[rows,None]
  z=np.minimum(u[:-1],u[1:])
  joint.extend(z.max(1));idx.extend(z.argmax(1))
 k=cand.argmax();ot=cand[k]-46*U//100
 joint=np.array(joint);idx=np.array(idx)
 order=(ot-np.maximum(w[:-1],w[1:])>joint)
 return dict(w=w,k=k,po=prices[k],px=idx[:k],buy=order[:k])
def audit(v):
 w=v['w'];k=int(v['k']);po=int(v['po']);px=v['px'];buy=v['buy']
 assert 1.22*S<k<len(w) and len(px)==len(buy)==k and buy.dtype==np.bool_
 assert px.dtype==np.int64 and 0<=po<=A and px.min()>=0 and px.max()<=A
 # Re-read policy and make an independent pass over all continuous cases.
 upper=0;minimum=10*U;ordered=10*U;op=None
 for rows,cost in grid(w):
  raw=cost-w[rows,None]
  upper=max(upper,int(raw.max()),int(cost.max())-46*U//100)
  if rows[0]<=k<=rows[-1]:op=int(cost[k-rows[0],po])-46*U//100
  ix=rows[:-1];ix=ix[ix<k]
  if len(ix):
   skip=ix[~buy[ix]];yes=ix[buy[ix]]
   if len(skip):
    for shift in [0,1]:
     minimum=min(minimum,int(raw[skip-rows[0]+shift,px[skip]].min()))
   if len(yes):ordered=min(ordered,-int(np.maximum(w[yes],w[yes+1]).max()))
 assert op is not None
 # x < -1 always orders, w(x)=0. x >= target is unreachable by
 # positive demand. On buying intervals -w(x) is affine. On the rest
 # the worst endpoint error is bounded by the second derivative.
 minimum=min(minimum,op,op+ordered)
 err_y=F(65,8*S*S);err_p=F(102,8*A*A)
 gu=F(upper+2,U)+2*err_y+err_p
 gl=F(minimum,U)-2*err_y
 # For y<=-1 or >=4, h(y-demand)>=1.1, R<=.57 (split at .68)
 # and w<=.47. Nonnegative w means both order/no order are bounded.
 assert 0<gl<=gu<1
 # Last one-step transformed return R-h(x')-.18*x' <= .57
 # because h(x')+.18*x'>=0. 0<=V(initial)<=.51. For the feasible
 # feedback terminal V<=.18*4+.47. These cover every finite horizon.
 return gl-F(12,10*HORIZ),gu+F(11,10*HORIZ)
def decide(stock,v):
 # Pure history-only policy. Never uses environment parameters at run time.
 i=math.floor(S*stock)+S
 if i<0 or (i<int(v['k']) and v['buy'][i]):
  return F(int(v['po']),A),F(int(v['k'])-S,S)
 if i>=int(v['k']):return F(1),stock
 return F(int(v['px'][i]),A),stock
def main(n,src,target):
 src=P(src);target=P(target);folder=target.parent
 sig=[hashlib.sha256(p.read_bytes()).hexdigest() for p in [src,src.with_name('data.npz')]]
 assert n=='P0465-large'and sig==['909d25b13e6ccc4240ed343c107b8d5bddc29a87f7cf336b03c913b8ef136d67','5bdf889628b86abcac17d651f4a9a8273af54f93c191db74d45e03d177316c5d']
 Y,V,pr=train(S,400)
 w=np.rint(V*U).astype('i8')
 rec=policy(w)
 f=folder/'inventory_policy41.npz'
 np.savez_compressed(f,**rec)
 with np.load(f,allow_pickle=False)as Z:lo,hi=audit(dict(Z))
 print('policy',rec['k']/S-1,rec['po']/A,'bound',float(lo),float(hi),'width',float(100*(hi-lo)/hi),flush=True)
 target.write_text(json.dumps(dict(problem_id=n[:5],inputs=sig,instance_sha256=sig[0],replay=True,lower_bound=str(lo),upper_bound=str(hi),sense='max',independently_checked=True,method='Bellman lower and upper support over all prices, continuous stock, uniform mixture and finite terminal correction',evidence=dict(file=f.name,sha256=hashlib.sha256(f.read_bytes()).hexdigest(),stock_den=S,price_den=A,potential_den=U))))
if __name__=='__main__':main(*sys.argv[1:4])

