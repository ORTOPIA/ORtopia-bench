from wing161 import *
V=N+2
def light(D):
 road,fly,due,fee,pen=[D[h]for h in ('road','fly','due','fee','pen')]
 z=np.zeros(V+N);clk=z[:V];z[-N:]=1.;mov=0.;clk[-1]=490.
 for p,f in zip(D['paths'],D['modes']):
  charge=0;eta=0.
  for i,j in zip(p,p[1:]):
   if i in f:
    m,g=f[i];clk[m]=clk[i]+fly[i,m];clk[g]=max(clk[g],clk[m]+fly[m,g])
    z[-N+m-1]=0.
    mov+=.43*(fly[i,m]+fly[m,g])
   clk[j]=max(clk[j],clk[i]+road[i,j]);mov+=.81*road[i,j]
   if j<N+1:z[-N+j-1]=0.
 obj=mov+pen[1:-1]@z[-N:]+fee@np.maximum(0.,clk-due)
 return obj,z
def stash(D,z,val):return (D['paths'].copy(),D['modes'].copy(),z,val)
def reset(D,s):
 p,f,z,v=s;D['paths']=p.copy();D['modes']=f.copy()
 return z,v
def verifybest(D,orig,val,out):
 E=D.copy();E['stride']=orig
 u,t=encode(E,E['modes']);assert abs(val-u)<1.e-5
 save(E,t,u,out)
def nearby(D,z,k,c,rng):
 if c and z[-N+c-1]>.5:
  d=np.array([D['road'][c,p].min() for p in D['paths']])
  k=np.argmin(d+rng.random(3)*3.)
  p=D['paths'][k]
  h=np.argmin(D['road'][c,p]+rng.random(len(p))*2.)
 else:
  p=D['paths'][k];h=rng.integers(len(p))
 return k,h
def run(path,out='anneal161',seconds=170,seed=1613):
 rng=np.random.default_rng(int(seed));now=time.time()
 D=prepare(start(path));orig=D['stride'];D['stride']=0
 val,z=light(D);best=first=val;elite=stash(D,z,val);tries=edits=cnt=0
 road,fly,due,fee,pen=[D[m]for m in ('road','fly','due','fee','pen')]
 for wave in range(2000):
  if time.time()>now+float(seconds):break
  z,val=reset(D,elite)
  k=rng.integers(K);h=rng.integers(len(D['paths'][k]))
  phase=rng.choice([.8,1.6,2.6,3.5,5.5]);last=0;charge=0.;focus=h
  for step in range(95):
   if time.time()>now+float(seconds):break
   T=phase*max(0.,1.-step/46.)
   if last and step%4==0 and rng.random()<.8:
    k,h=nearby(D,z,k,last,rng)
   elif step%11==0 and rng.random()<.3:
    k=rng.integers(K);h=rng.integers(len(D['paths'][k]))
   p=D['paths'][k];f=D['modes'][k];bb=idle(p,f)
   w=int(rng.integers(2,6))
   mid=int(np.clip(h+rng.normal()*[1.,2.,3.,4.][step%4],0,len(p)-1))
   start0=int(np.clip(mid-rng.integers(0,w+1),0,len(p)-w-1))
   lo=max(x for x in bb if x<=start0)
   hi=min(x for x in bb if x>=start0+w)
   desc=describe(D,z,k,lo,hi)
   old=desc[8];limit=int(rng.integers(9,12))
   if len(old)>limit:continue
   pool=extend(D,z,desc,limit,rng,rng.uniform(.1,2.25))
   if last and last not in pool and z[-N+last-1]>.5 and len(old)<limit and road[last,p[lo:hi+1]].min()<9:pool[-1]=last
   J=program(D,desc,pool,2+(int(rng.integers(3)==0)),7.5,110000,True,10.)
   _,_,cost,take,parent,stepid,states=J[2];tries+=1;cnt+=states
   delta=cost-desc[9]
   sel=int(np.argmin(cost))
   if delta[sel]>-1.e-6:
    if T<.05:continue
    candidates=np.flatnonzero((delta>1.e-6)&(delta<5*T)&(delta<best-val+max(3.,phase*4.)))
    if not len(candidates):continue
    weights=delta[candidates]-T*rng.gumbel(size=len(candidates))
    sel=candidates[np.argmin(weights)]
    if step>0 and rng.random()>math.exp(-delta[sel]/T):continue
   oldmask=(1<<len(old))-1;dropped=oldmask&~int(sel)
   if dropped:
    misses=[x for i,x in enumerate(old)if (dropped>>i)&1]
    last=misses[rng.integers(len(misses))]
   else:last=0
   splice(D,desc,J,sel);u,y=light(D)
   assert abs(val+delta[sel]-u)<1.e-5,(val,u,delta[sel])
   val,z=u,y;edits+=1
   h=int(lo+(hi-lo)//2)
   if val<best-1.e-6:
    best=val;elite=stash(D,z,val)
    print('elite',wave,step,k,best,'steps',tries,'edits',edits,'t',round(time.time()-now,1),flush=True)
    verifybest(D,orig,val,out)
   if val>best+phase*7:break
  if wave%25==0:print('wave',wave,'states',cnt,'tries',tries,'edits',edits,'best',best,'elapsed',round(time.time()-now,1),flush=True)
 print('finish',first,best,flush=True)
if __name__=='__main__':run(*sys.argv[1:])
