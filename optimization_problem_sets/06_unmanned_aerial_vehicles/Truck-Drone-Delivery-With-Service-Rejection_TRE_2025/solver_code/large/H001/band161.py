from wing161 import *
V=N+2
# Transition table. The truck and drone are together at each block boundary.
@njit
def addblock(buf,n,x,y,m,a,b,c,seq,road,fly,due,fee,pen,permit,W,limit,force):
 lo=y;hi=y
 for u in (m,a,b,c):
  if u:
   lo=min(lo,u);hi=max(hi,u)
 if hi-lo>=W:return n
 if n>=len(buf):return n
 i=seq[x];j=seq[y];t=0.;cash=0.;last=i;eta=0.;mask=0;count=0
 if m:
  z=seq[m];delivery=fly[i,z];eta=delivery+fly[z,j]
  if not permit[z] or eta>2.75:return n
  cash=.43*eta-pen[z];mask=1<<(hi-m)
  buf[n,10]=delivery-due[z];buf[n,11]=fee[z];count=1
 for u in (a,b,c,y):
  if not u:continue
  w=seq[u]
  if mask&(1<<(hi-u))or u==x:return n
  mask|=1<<(hi-u)
  elapsed=road[last,w];t+=elapsed
  if not force:
   if t>limit and a:return n
   if u!=y and m:
    # If recovery at a prior stop is certainly no slower and no more expensive,
    # it weakly dominates staying aloft to the final truck stop.
    first=delivery+fly[seq[m],w]
    if first<=eta and first<=t:return n
  cash+=.81*elapsed-pen[w]
  if u==y:t=max(t,eta)
  buf[n,10+count*2]=t-due[w];buf[n,11+count*2]=fee[w];count+=1;last=w
 buf[n,0]=y;buf[n,1]=hi;buf[n,2]=lo;buf[n,3]=mask
 buf[n,4]=m;buf[n,5]=a;buf[n,6]=b;buf[n,7]=c
 buf[n,8]=t;buf[n,9]=cash
 for u in range(count,5):buf[n,10+u*2]=0.;buf[n,11+u*2]=0.
 return n+1
@njit
def blocks(seq,old,road,fly,due,fee,pen,permit,W,F,span,limit):
 stop=len(seq)-1
 buf=np.empty((len(seq)*625,20));off=np.zeros(len(seq),np.int32)
 n=0
 for x in range(stop):
  off[x]=n
  if old[x,0]>0:
   n=addblock(buf,n,x,old[x,0],old[x,1],old[x,2],old[x,3],old[x,4],seq,road,fly,due,fee,pen,permit,W,limit,True)
  left=max(1,x-W+1);right=min(stop+1,x+W+F+1)
  for y in range(left,right):
   if y==x:continue
   if x and y<stop and road[seq[x],seq[y]]>12.:continue
   n=addblock(buf,n,x,y,0,0,0,0,seq,road,fly,due,fee,pen,permit,W,limit,False)
   for m in range(max(left,y-W+1),min(right,stop,y+W)):
    if m==x or m==y or not permit[seq[m]] or fly[seq[x],seq[m]]+fly[seq[m],seq[y]]>2.75:continue
    n=addblock(buf,n,x,y,m,0,0,0,seq,road,fly,due,fee,pen,permit,W,limit,False)
    if span<2:continue
    low=max(left,max(y,m)-W+1);high=min(right,stop,min(y,m)+W)
    for a in range(low,high):
     if a==x or a==y or a==m:continue
     n=addblock(buf,n,x,y,m,a,0,0,seq,road,fly,due,fee,pen,permit,W,limit,False)
     if span<3:continue
     for b in range(low,high):
      if b==x or b==y or b==m or b==a:continue
      n=addblock(buf,n,x,y,m,a,b,0,seq,road,fly,due,fee,pen,permit,W,limit,False)
 off[-1]=n
 return buf[:n],off
@njit
def smooth(x,s):
 if abs(x)<1.e-7:return 0
 if x<=-2*s:return 1
 if x<=-.6*s:return 2
 if x<0:return 3
 if x<=.6*s:return 4
 if x<=2*s:return 5
 return 6
@njit
def band(seq,ref,slope,Q,off,W,F,bandwidth,scale):
 end=len(seq)-1;count=1<<W;top=count-1
 B=7
 stride=B*W;layer=stride*count;n=(end+1)*layer
 clock=np.zeros(n);value=np.full(n,1.e12);prev=np.full(n,-1,np.int32);arc=prev.copy()
 value[stride]=0.;target=-1;best=1.e9;visited=0
 for R in range(end):
  # Circular ordering is unnecessary; the largest visited position is monotone.
  for mask in range(1,count,2):
   for delta in range(min(W,R+1)):
    if not ((mask>>delta)&1):continue
    x=R-delta
    if R and not x:continue
    at0=R*layer+stride*mask+B*delta
    for slot in range(B):
     h=at0+slot
     if value[h]>1.e9:continue
     visited+=1
     t=clock[h];fixed=value[h]
     for a in range(off[x],off[x+1]):
      hi=int(Q[a,1]);lo=int(Q[a,2]);y=int(Q[a,0])
      if hi>R+F or lo<=R-W:continue
      H=max(R,hi);bits=int(Q[a,3])<<(H-hi)
      used=(mask<<(H-R))&top
      if used&bits:continue
      when=t+Q[a,8]
      if when>490. or (y<end and abs(when-ref[H])>bandwidth):continue
      v=fixed+Q[a,9]
      for j in range(10,20,2):v+=Q[a,j+1]*max(0.,t+Q[a,j])
      if y==end:
       if v<best:best=v;target=h;ending=a
       continue
      drift=when-ref[H]
      ix=H*layer+stride*(used|bits)+B*(H-y)+smooth(drift,scale)
      if v-value[ix]+slope[H]*(when-clock[ix])<-1.e-8:
       value[ix]=v;clock[ix]=when;prev[ix]=h;arc[ix]=a
 if target<0:return 1.e8,np.empty(0,np.int32),visited
 path=np.empty(end+1,np.int32);path[0]=ending;k=1
 while target!=stride:
  path[k]=arc[target];k+=1;target=prev[target]
 return best,path[:k][::-1],visited
def ordering(D,z,k,rng,W,F,noise,maxmiss):
 p=D['paths'][k];f=D['modes'][k];clk=z[K*D['stride']:K*D['stride']+N+2]
 road,fly,due,fee,pen=[D[h]for h in ('road','fly','due','fee','pen')]
 gaps=idle(p,f);order=[];ref=[];real=[];ast=[]
 free=np.flatnonzero(z[-N:]>.5)+1
 dist=np.minimum(road[free[:,None],p[:-1]],road[free[:,None],p[1:]])
 alpha=road[free[:,None],p[:-1]]+road[free[:,None],p[1:]]-road[p[:-1],p[1:]]
 offset=clk[p[:-1]]+dist*.45
 merit=.4*alpha+.6*dist+.14*(fee[free,None]*np.maximum(0.,offset-due[free,None])-pen[free,None])
 key=merit+rng.gumbel(size=merit.shape)*noise
 idx=key.argmin(1);best=key[np.arange(len(free)),idx]
 ranks=np.argsort(best)
 ops=[[]for i in range(len(p))]
 for i in ranks[:maxmiss]:
  if best[i]>2.5:continue
  ops[idx[i]].append(int(free[i]))
 order=[0];ref=[0.];real=[False]
 for l,r in zip(gaps,gaps[1:]):
  x=p[l];y=p[r]
  m=f[x][0]if x in f else 0
  num=r-l+bool(m)
  extra=[u for i in range(l,r)for u in ops[i]]
  if num>min(W,F)or r-l>4:return None
  extra=extra[:min(W,F)-num]
  for u in extra:order.append(u);ref.append(clk[x]+1.);real.append(False)
  if m:order.append(m);ref.append(clk[m]);real.append(True)
  for i in range(l+1,r+1):order.append(p[i]);ref.append(clk[p[i]]);real.append(True)
  ast.append((int(x),[int(y),int(m),*map(int,p[l+1:r])]))
 seq=np.array(order,np.int32);old=np.zeros((len(seq),5),np.int32)
 pos={x:i for i,x in enumerate(seq)}
 for i,block in ast:old[pos[i],:len(block)]=[pos[x]if x else 0 for x in block]
 arr=np.array(ref,float);inc=np.where(np.array(real)&(arr>due[seq]),fee[seq],0.)
 return seq,old,arr,np.cumsum(inc[::-1])[::-1]-inc
def routecash(D,z,k):
 p=D['paths'][k];f=D['modes'][k];clk=z[K*D['stride']:K*D['stride']+N+2]
 road,fly,due,fee,pen=[D[h]for h in ('road','fly','due','fee','pen')]
 ids=np.array([*p[1:-1],*[m for m,t in f.values()]])
 return .81*road[p[:-1],p[1:]].sum()+.43*sum(fly[i,m]+fly[m,t]for i,(m,t)in f.items())+(fee[ids]@np.maximum(0.,clk[ids]-due[ids]))-pen[ids].sum()
def reroute(D,z,k,rng,W=6,F=6,noise=.6,span=2,cap=100,tol=7.,scale=1.):
 desk=ordering(D,z,k,rng,W,F,noise,cap)
 if desk is None:return None
 seq,old,ref,slope=desk
 road,fly,due,fee,pen,load=[D[h]for h in ('road','fly','due','fee','pen','demand')]
 permit=np.r_[False,source.a['permit']&(source.a['demand']<=5),False]
 q,st=blocks(seq,old,road,fly,due,fee,pen,permit,W,F,span,9.)
 if len(q)>=625*len(seq):print('capacity',len(q));return None
 base=routecash(D,z,k)
 val,ids,n=band(seq,ref,slope,q,st,W,F,tol,scale)
 if val>1.e7:return None
 path=[0];f={}
 for r in ids:
  y=int(q[r,0]);m,a,b,c=map(int,q[r,4:8])
  if m:f[path[-1]]=(seq[m],seq[y])
  for i in (a,b,c,y):
   if i:path.append(seq[i])
 if load[path].sum()+sum(load[m]for m,t in f.values())>1215:return None
 return base-val,np.array(path),f,n,len(q),len(seq)
def run(path,out='band161',seconds=180,seed=16113):
 D=start(path);v,z=encode(D,D['modes']);first=v;now=time.time();rng=np.random.default_rng(int(seed))
 for it in range(80):
  W=[6,7,7,8,6,7,8,7][it%8];F=W
  for k in rng.permutation(K):
   if time.time()-now>float(seconds):break
   result=reroute(D,z,k,rng,W,F,[.25,.6,.08,.85,1.5][it%5],2+int(it%3==2),[75,120,55][it%3],[7.,12.,5.][it%3],[.7,1.6,2.4][it%3])
   if not result:print('skip',k,it,flush=True);continue
   gain,p,f,n,t,m=result
   print('band',it,W,k,'gain',round(gain,6),'states',n,'blocks',t,m,'time',round(time.time()-now,2),flush=True)
   if gain>1.e-5:
    D['paths'][k]=p;D['modes'][k]=f
    val,y=encode(D,D['modes']);assert abs(val-v+gain)<1.e-5,(val,v,gain)
    z=y;v=val;save(D,z,v,out)
  if time.time()-now>float(seconds):break
 print('complete',first,v,flush=True)
if __name__=='__main__':run(*sys.argv[1:])
