from ring159 import *
@njit
def widen(ptr,mask,leaf):
 n=len(ptr)-1;src=np.empty(len(mask),np.int32)
 for i in range(n):
  for k in range(ptr[i],ptr[i+1]):
   src[k]=i;t=leaf[k]
   if t<0 or abs(i-t)>5:continue
   s=min(i,t);w=(int(mask[k])<<(i-s))|1<<(t-s)
   if w<64:
    src[k]=s;mask[k]=w;leaf[k]=-1
 return scatter(n,src,mask,leaf)
def get6():
 ptr,mask,leaf,offer,free,u=get()
 p,m,l=widen(ptr,mask,leaf)
 offer[:]=False
 offer[l[l>=0]]=True
 return p,m,l,offer,free,u
@njit
def solve6(ptr,mask,leaf,offer,free,p,S):
 n=len(p);f=np.zeros(32,np.int64);g=f.copy();rec=np.zeros((n,16),np.int32)
 best=np.empty(32,np.int64);opt=np.empty(32,np.int32);which=opt.copy()
 for i in range(n-1,-1,-1):
  for j in range(16):g[2*j+1]=f[j];g[2*j]=10**16
  tot=0
  for j in range(32):best[j]=10**16
  for k in range(ptr[i],ptr[i+1]):
   w=mask[k]>>1;t=leaf[k]
   if t==-2:continue
   v=S if t==-1 else S-p[t]
   if best[w]==10**16:which[tot]=w;tot+=1
   if v<best[w]:best[w]=v;opt[w]=k
  if offer[i] and p[i]<best[0]:best[0]=p[i];opt[0]=-1
  if free[i] and 0<best[0]:best[0]=0;opt[0]=-2
  for z in range(tot):
   w=which[z];charge=best[w]
   for j in range(16):
    if w&j:continue
    v=charge+f[w|j]
    if v<g[2*j]:g[2*j]=v;rec[i,j]=opt[w]
  f,g=g,f
 dx=np.zeros(n,np.int16);cur=0
 for i in range(n):
  if cur&1:cur>>=1;continue
  k=rec[i,cur>>1]
  if k<0:
   if k==-1:dx[i]+=1
  else:
   cur|=mask[k];t=leaf[k]
   if t>=0:dx[t]-=1
  cur>>=1
 return f[0],dx

@njit
def advance(p,grad,h,r,stepsize):
 bad=0;norm=0.;dot=0.
 for i in range(len(p)):
  a=grad[i];bad+=abs(a);dot+=a*h[i]
  h[i]=.82*h[i]+.18*a;r[i]=.92*r[i]+.08*a*a
  norm+=h[i]*h[i]
  p[i]+=int(round(stepsize*h[i]/np.sqrt(.03+r[i])))
 return bad,norm,dot
def run(seconds):
 *built,u=get6()
 p=np.rint(-np.load('cert23.npz')['multipliers'][u]*S).astype(np.int64)
 if P('wide159.npz').exists():p=np.load('wide159.npz')['p']
 now=time.time();best=0.;h=np.zeros(len(p));r=h.copy()
 bestp=p.copy()
 for i in range(1200):
  v,dx=solve6(*built,p,S)
  old=v>best
  if old:bestp=p.copy();best=v
  step=.018*max(.02,(.97**(i/2)))
  bad,norm,dot=advance(p,dx,h,r,step*S)
  if i<10 or i%20==0:
   print('step',i,v/S,'best',best/S,'viol',bad,round(norm),round(dot),round(time.time()-now,2),flush=True)
   np.savez('wide159.npz',p=bestp)
  if time.time()-now>seconds:break
 np.savez('wide159.npz',p=bestp)
 print('best',best/S,'ceil',-(-best//S),flush=True)
if __name__=='__main__':run(float(sys.argv[1])if len(sys.argv)>1 else 70.)
