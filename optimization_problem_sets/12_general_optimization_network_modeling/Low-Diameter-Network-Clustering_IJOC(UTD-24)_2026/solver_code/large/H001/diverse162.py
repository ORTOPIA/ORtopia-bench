"""Exact forest neighborhoods for P0198. Every optimized row is a complete, legal club.
The vertices are ordered along the instance's spanning cycle. A club within
five consecutive positions is local. Otherwise allow any projected local club
with one external matched leaf. Other incumbent clubs are locked unchanged.
Draw interval boundaries avoiding each current local projection. Free a forest
of crossing matching edges and freeze others at their current status. A child
interval sends its parent three costs (edge absent, serve partner, served by
partner), computed by integral width-4 dynamic programming. Reconstruction
requires consistent use on both sides of each edge. Random tie costs are
subordinate to saving even one club.
"""
from wide159 import *
INF=10**17
BIG=10**9
@njit
def classify(ptr,mask,leaf,partner,off,mem):
 n=len(partner)
 fixed=np.zeros(n,np.bool_);keep=np.zeros(len(off)-1,np.bool_)
 role=np.zeros(n,np.int32);sol=np.full(n,-3,np.int32)
 for i in range(n):
  for j in range(ptr[i],ptr[i+1]):
   t=leaf[j]
   if t<0:continue
   y=partner[t]
   if y<i or y>=i+6 or not (mask[j]>>(y-i)&1):leaf[j]=-2
 for h in range(len(off)-1):
  v=np.sort(mem[off[h]:off[h+1]])
  found=False
  for x in v:
   for j in range(ptr[x],ptr[x+1]):
    t=leaf[j];m=mask[j]
    if t==-2:continue
    hit=0
    for z in v:
     if z==t or (0<=z-x<=5 and (m>>(z-x)&1)):hit+=1
    if hit<len(v):continue
    count=int(t>=0)
    for q in range(6):count+=m>>q&1
    if count!=len(v):continue
    sol[x]=j
    if t>=0:role[t]=2;role[partner[t]]=1;sol[t]=-1
    found=True;break
   if found:break
  if found:continue
  keep[h]=True
  for z in v:fixed[z]=True;sol[z]=-2
 return fixed,keep,role,sol

@njit
def rebuild(sol,mask,leaf,u,off0,mem0,keep):
 n=len(u);m=np.sum(sol>=0)+np.sum(keep)
 off=np.empty(m+1,np.int32);off[0]=0;mem=np.empty(n,np.int32)
 k=0;g=0
 for i in range(n):
  j=sol[i]
  if j<0:continue
  for h in range(6):
   if mask[j]>>h&1:mem[k]=u[i+h];k+=1
  if leaf[j]>=0:mem[k]=u[leaf[j]];k+=1
  g+=1;off[g]=k
 for i in range(len(keep)):
  if keep[i]:
   for h in range(off0[i],off0[i+1]):mem[k]=mem0[h];k+=1
   g+=1;off[g]=k
 assert k==n and g==m
 return off,mem
@njit
def findroot(uf,i):
 while uf[i]>=0:
  if uf[uf[i]]>=0:uf[i]=uf[uf[i]]
  i=uf[i]
 return i
@njit
def scoredges(block,role,partner,mask,leaf,ptr,edge):
 n=len(partner);cost=np.full((n,3),120,np.int32)
 limit=np.max(block[1:]-block[:-1]);fv=np.zeros((limit+1,32),np.int32)
 rs=np.empty(32,np.int32);nexts=rs.copy()
 bad=np.full(len(leaf),-2,np.int32);alt=np.zeros(len(leaf),np.int32)
 for h in range(len(block)-1):
  low=block[h];high=block[h+1]
  fv[high-low,:]=0
  for i in range(high-1,low-1,-1):
   z=i-low
   for j in range(16):
    fv[z,2*j+1]=fv[z+1,j]
    fv[z,2*j]=fv[z+1,j] if role[i]==2 else 120
   for k in range(ptr[i],ptr[i+1]):
    t=leaf[k];w=mask[k]
    if t==-2 or (high-i<6 and w>>(high-i)):continue
    center=partner[t] if t>=0 else -1;diff=-1
    bits=w;s=0
    while bits:
     if bits&1:
      r=int(center==i+s)
      if role[i+s]!=r:
       if diff!=-1:diff=-2;break
       diff=i+s;alt[k]=r
     bits>>=1;s+=1
    bad[k]=diff
    if diff!=-1:continue
    w>>=1
    for j in range(16):
     if not w&j:fv[z,j*2]=min(fv[z,j*2],1+fv[z+1,j|w])
  base=fv[0,0];assert base<100
  rs[:]=120;rs[0]=0
  for i in range(low,high):
   z=i-low
   nexts[:]=120
   for j in range(16):
    nexts[j]=rs[2*j+1]
    if role[i]==2:nexts[j]=min(nexts[j],rs[2*j])
    else:cost[i,2]=min(cost[i,2],rs[2*j]+fv[z+1,j]-base)
   for k in range(ptr[i],ptr[i+1]):
    diff=bad[k]
    if diff==-2:continue
    w=mask[k]>>1
    if diff==-1:
     for j in range(16):
      if not w&j:nexts[j|w]=min(nexts[j|w],rs[2*j]+1)
    else:
     new=120
     for j in range(16):
      if not w&j:new=min(new,rs[2*j]+1+fv[z+1,j|w]-base)
     cost[diff,alt[k]]=min(cost[diff,alt[k]],new)
   rs,nexts=nexts,rs
 rank=np.zeros(len(edge),np.float64)
 for h in range(len(edge)):
  x=edge[h];y=partner[x]
  combined=min(cost[x,0]+cost[y,0],cost[x,1]+cost[y,2],cost[x,2]+cost[y,1])
  rank[h]=combined+np.random.random()*.825
 return edge[np.argsort(rank)]
@njit
def marginals(block,role,partner,mask,leaf,ptr,edge,price,pen,jitter):
 n=len(partner);BIGV=10**8;cost=np.full((n,3),BIGV,np.int32)
 limit=np.max(block[1:]-block[:-1]);fv=np.empty((limit+1,32),np.int32)
 rs=np.empty(32,np.int32);nexts=rs.copy()
 charges=np.full(len(mask),BIGV,np.int32)
 for h in range(len(block)-1):
  low=block[h];high=block[h+1]
  fv[high-low,:]=0
  for i in range(high-1,low-1,-1):
   z=i-low
   for j in range(16):
    fv[z,2*j+1]=fv[z+1,j]
    fv[z,2*j]=fv[z+1,j]+price[i]+pen*int(role[i]!=2) if partner[i]>=0 else BIGV
   for k in range(ptr[i],ptr[i+1]):
    t=leaf[k];w=mask[k]
    if t==-2 or (high-i<6 and w>>(high-i)):continue
    center=partner[t] if t>=0 else -1
    c=1000-(price[t] if t>=0 else 0)
    bits=w;s=0
    while bits:
     if bits&1 and role[i+s]!=int(center==i+s):c+=pen
     bits>>=1;s+=1
    charges[k]=c;w>>=1
    for j in range(16):
     if not w&j:fv[z,j*2]=min(fv[z,j*2],c+fv[z+1,j|w])
  base=fv[0,0]
  rs[:]=BIGV;rs[0]=0
  for i in range(low,high):
   z=i-low;nexts[:]=BIGV
   for j in range(16):
    nexts[j]=rs[2*j+1]
    if partner[i]>=0:
     v=rs[2*j]+price[i]+pen*int(role[i]!=2)
     nexts[j]=min(nexts[j],v)
     cost[i,2]=min(cost[i,2],v+fv[z+1,j]-base)
   for k in range(ptr[i],ptr[i+1]):
    if charges[k]>=BIGV:continue
    w=mask[k]>>1;best=BIGV
    for j in range(16):
     if not w&j:
      v=rs[2*j]+charges[k]
      nexts[j|w]=min(nexts[j|w],v)
      best=min(best,v+fv[z+1,j|w]-base)
    t=leaf[k];center=partner[t] if t>=0 else -1
    bits=mask[k];s=0
    while bits:
     if bits&1:
      q=int(center==i+s)
      cost[i+s,q]=min(cost[i+s,q],best)
     bits>>=1;s+=1
   rs,nexts=nexts,rs
 rank=np.empty(len(edge),np.float64)
 for h in range(len(edge)):
  x=edge[h];y=partner[x]
  inc=cost[x,role[x]]+cost[y,role[y]]
  val=BIGV
  for a in range(3):
   if role[x]!=a:val=min(val,cost[x,a]+cost[y,0 if a==0 else 3-a])
  rank[h]=val-inc+np.random.random()*jitter + np.random.random()*(120 if role[x] else 0)
 return edge[np.argsort(rank)]
@njit
def forest(sol,role,partner,mask,edge,span,fixed,leaf,clubs,prices,pen,jitter):
 n=len(sol)
 which=np.empty(n,np.int32);ptr=np.empty(n+1,np.int32);ptr[0]=0
 m=0;last=-1;target=np.random.randint(max(1,span//2),span+2)
 for i in range(n):
  r=sol[i]
  if r>=0:
   v=mask[r];h=i
   while v>1:v>>=1;h+=1
   if h>last:last=h
  which[i]=m
  if i==n-1 or (i>=last and i-ptr[m]+1>=target):
   m+=1;ptr[m]=i+1;target=np.random.randint(max(1,span//2),span+2)
 uf=np.full(m,-1,np.int32);selected=np.zeros(n,np.bool_)
 edge=marginals(ptr[:m+1],role,partner,mask,leaf,clubs,edge,prices,pen,jitter)
 for i in edge:
  j=partner[i]
  if fixed[i] or fixed[j]:continue
  x=findroot(uf,which[i]);y=findroot(uf,which[j])
  if x==y:continue
  if uf[x]>uf[y]:x,y=y,x
  uf[x]+=uf[y];uf[y]=x;selected[i]=True;selected[j]=True
 order=np.empty(m,np.int32);parent=np.full(m,-2,np.int32)
 k=0
 for g in range(m):
  if parent[g]!=-2:continue
  parent[g]=-1;h=k;order[k]=g;k+=1
  while h<k:
   x=order[h];h+=1
   for i in range(ptr[x],ptr[x+1]):
    if selected[i]:
     j=partner[i];target=which[j]
     if parent[target]==-2:
      parent[target]=j;order[k]=target;k+=1
 assert k==m
 return order,parent,ptr[:m+1]

@njit
def price(groups,parent,blocks,ptr,mask,leaf,partner,fixed,role,sol,rseed,diversity,turn):
 n=len(sol);msg=np.full((n,3),INF,np.int64)
 for i in range(n):msg[i,role[i]]=0
 rec=np.empty((3,n,16),np.int32)
 f=np.empty(32,np.int64);g=f.copy()
 best=f.copy();opt=np.empty(32,np.int32);which=opt.copy()
 for step in range(len(groups)-1,-1,-1):
  block=groups[step];p=parent[block]
  low=blocks[block];high=blocks[block+1];ways=1 if p<0 else 3
  for state in range(ways):
   if p>=0:
    msg[p,:]=INF;msg[p,state]=0
   f[:]=0
   for i in range(high-1,low-1,-1):
    for j in range(16):g[2*j+1]=f[j];g[2*j]=INF
    tot=1;which[0]=0
    for j in range(32):best[j]=INF
    if fixed[i]:best[0]=0;opt[0]=-2
    else:
     if msg[i,2]<INF:best[0]=msg[i,2];opt[0]=-1
     for k in range(ptr[i],ptr[i+1]):
      w=mask[k];t=leaf[k]
      if t==-2 or (w>>(high-i) if high-i<6 else 0):continue
      center=partner[t] if t>=0 else -1
      value=BIG+((k*104729+rseed*(k%8191+1))%251)+diversity*int(sol[i]==k)+turn*int(t>=0)
      h=0;bits=w
      while bits>0:
       if bits&1:
        if fixed[i+h]:value=INF;break
        value+=msg[i+h,int(center==i+h)]
        if value>=INF:break
       h+=1;bits>>=1
      if value>=INF:continue
      w>>=1
      if best[w]==INF:which[tot]=w;tot+=1
      if value<best[w]:best[w]=value;opt[w]=k
    for z in range(tot):
     w=which[z];charge=best[w]
     if charge>=INF:continue
     for j in range(16):
      if w&j:continue
      v=charge+f[w|j]
      if v<g[2*j]:g[2*j]=v;rec[state,i,j]=opt[w]
    f,g=g,f
   if p>=0:
    opposite=0 if state==0 else 3-state
    msg[partner[p],opposite]=f[0]
   else:assert f[0]<INF
 sol[:]=-3;role[:]=0
 for block in groups:
  low=blocks[block];high=blocks[block+1]
  p=parent[block]
  state=0 if p<0 or role[partner[p]]==0 else 3-role[partner[p]]
  state_mask=0
  for i in range(low,high):
   if state_mask&1:state_mask>>=1;continue
   k=rec[state,i,state_mask>>1];sol[i]=k
   if k==-1:role[i]=2
   elif k>=0:
    state_mask|=mask[k]
    if leaf[k]>=0:role[partner[leaf[k]]]=1
   state_mask>>=1
  assert state_mask==0
 for i in range(n):
  if role[i]:assert partner[i]>=0 and role[i]+role[partner[i]]==3

@njit
def seedrng(seed):
 np.random.seed(seed)
def run(seconds=60,seed=198159,source='forest6.npz',name='ranked159.npz'):
 rng=np.random.default_rng(seed);seedrng(seed)
 d,a,u,inv=getdata();ptr,mask,leaf,offer,free,_=get6()
 raw=dict(np.load(source));off=raw['offset'];mem=raw['members']
 n=len(u)
 edge=inv[a['edges'][n:]];span=np.abs(edge[:,0]-edge[:,1]);edge=edge[(span>7)&(span<n-7)]
 partner=np.full(n,-1,np.int32);partner[edge[:,0]]=edge[:,1];partner[edge[:,1]]=edge[:,0]
 fixed,keep,role,sol=classify(ptr,mask,leaf,partner,off,inv[mem]);print('fixed',int(fixed.sum()))
 best=len(off)-1
 assert best==np.sum(sol>=0)+keep.sum()
 print('initial',best,'fixed',keep.sum(),'remote',np.sum(role==1),flush=True)
 def save():
  o,m=rebuild(sol,mask,leaf,u,off,mem,keep)
  result=dict(offset=o,members=m)
  check=model.verify(d,a,result);assert check['passed'] and check['objective']==best
  np.savez('diversity162tmp.npz',**result);P('diversity162tmp.npz').replace(name)
 pairs=edge[:,0].copy()
 t0=time.time();saved=best
 prices=np.rint(np.load('wide159.npz')['p']/10000).astype(np.int32)
 for it in range(4100):
  pen=int(rng.choice([0,20,86,140,320,614,1100,1650]))
  jitter=int(rng.choice([8,35,83,138,400,850]))
  rng.shuffle(pairs)
  width=[5,6,10,12,15,18,27,33,48,80][it%10]
  blocks=forest(sol,role,partner,mask,pairs,width,fixed,leaf,ptr,prices,pen,jitter)
  price(*blocks,ptr,mask,leaf,partner,fixed,role,sol,int(rng.integers(100000000)),[430,125,10,0,35,540,90][it%7],int(rng.choice([-220,-70,-10,0,40,175])))
  val=int(np.sum(sol>=0)+keep.sum())
  assert val<=best
  if it<5 or it%3==0:print('forest',it,len(blocks[0]),np.sum(blocks[1]>=0),val,'gain',best-val,'elapsed',round(time.time()-t0,2),flush=True)
  best=val
  if it%6==0 and saved>best:save();saved=best
  if time.time()-t0>=seconds:break
 if best<saved:save()
 print('final',best,flush=True)
if __name__=='__main__':run(*[a if i>=2 else int(a)for i,a in enumerate(sys.argv[1:])])
