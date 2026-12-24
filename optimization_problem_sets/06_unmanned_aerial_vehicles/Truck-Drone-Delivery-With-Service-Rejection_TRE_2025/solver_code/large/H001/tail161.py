from wing161 import *
@njit
def arcs(ids,road,fly,due,fee,pen,permit,span,reach):
 n=len(ids)-2
 q=np.empty((max(18000,(n+2)*1150),15),np.float64)
 count=0;starts=np.zeros(n+2,np.int32)
 for x in range(n+1):
  starts[x]=count
  i=ids[x]
  for y in range(n+1,0,-1):
   if x==y:continue
   j=ids[y]
   if y<=n and road[i,j]>reach:continue
   count=append(q,count,x,y,0,0,0,ids,road,fly,due,fee,pen)
   for m in range(1,n+1):
    if m==x or m==y or not permit[ids[m]] or fly[i,ids[m]]+fly[ids[m],j]>2.75:continue
    count=append(q,count,x,y,0,0,m,ids,road,fly,due,fee,pen)
    if span<2:continue
    for a in range(1,n+1):
     if a==x or a==y or a==m:continue
     sa=road[i,ids[a]];ab=road[ids[a],j]
     if sa+ab<=8.2:count=append(q,count,x,y,a,0,m,ids,road,fly,due,fee,pen)
     if span<3 or sa>6.:continue
     for b in range(1,n+1):
      if b==x or b==y or b==m or b==a:continue
      tot=sa+road[ids[a],ids[b]]+road[ids[b],j]
      if tot<=7.:count=append(q,count,x,y,a,b,m,ids,road,fly,due,fee,pen)
 starts[n+1]=count
 return q[:count],starts
@njit
def search(ids,q,starts,t0,t1,row,prize,load,left,base,last,slack,trust,beam,cap,pace,oldtime,slopes,alpha,gamma):
 n=len(ids)-2
 mask1=np.zeros(len(q),np.int64);mask2=mask1.copy();size=np.zeros(len(q),np.int32);mass=size.copy()
 for j in range(len(q)):
  for pos in (int(q[j,0]),int(q[j,4]),int(q[j,5]),int(q[j,6])):
   if not pos or pos>n:continue
   if pos<=63:mask1[j]|=1<<(pos-1)
   else:mask2[j]|=1<<(pos-64)
   size[j]+=1;mass[j]+=load[ids[pos]]
 lanes=(n+1)*beam;total=lanes*(cap+1)
 prev=np.empty(total,np.int32);step=prev.copy();nc=np.zeros((cap+1)*(n+1),np.int32)
 tm=np.empty(total);val=np.empty(total);score=np.empty(total);w=prev.copy()
 a=np.zeros(total,np.int64);b=a.copy();nc[0]=1
 tm[0]=t0;val[0]=0.;w[0]=0;prev[0]=-1;best=base;st=-1;fin=-1;tests=0;updates=0
 credit=tailrow(row,0.)
 for s in range(cap+1):
  for x in range(n+1):
   idx=s*(n+1)+x
   for h in range(idx*beam,idx*beam+nc[idx]):
    t=tm[h];v=val[h]
    for j in range(starts[x],starts[x+1]):
     if (a[h]&mask1[j])or(b[h]&mask2[j]):continue
     g=s+size[j];m=w[h]+mass[j]
     if g>cap or m>left:continue
     y=int(q[j,0]);at=t+q[j,2]
     if at+pace[y]>min(t1+slack,t1+490.-last):continue
     tests+=1;z=v+q[j,3]
     for u in range(7,15,2):z+=max(0.,q[j,u]+t)*q[j,u+1]
     if y==n+1:
      exact=z+tailrow(row,at-t1)-credit
      if exact<best-1.e-7:best=exact;st=h;fin=j
      continue
     dt=at-oldtime[g]
     key=z+alpha*slopes[g]*dt+.055*max(0.,abs(dt)-trust)**2
     cell=g*(n+1)+y;beg=cell*beam;r=nc[cell];slot=beg+r
     if r>=beam and key>=score[beg]-1.e-8:continue
     a1=a[h]|mask1[j];b1=b[h]|mask2[j]
     for pos in range(beg,beg+r):
      if a[pos]==a1 and b[pos]==b1 and (abs(at-tm[pos])<=gamma or (tm[pos]<=at and val[pos]<=z)or (at<=tm[pos] and z<=val[pos])):
       slot=pos if key<score[pos]-1.e-8 else -1
       break
     if slot<0:continue
     if slot==beg+r:
      if r<beam:nc[cell]+=1;r+=1
      else:slot=beg
     a[slot]=a1;b[slot]=b1;tm[slot]=at;val[slot]=z;w[slot]=m;score[slot]=key;prev[slot]=h;step[slot]=j;updates+=1
     if r>=beam and (slot==beg or score[slot]>score[beg] or updates==1 or r==1 or slot==beg+r-1):
      # For the first full insertion, or replacing the worst candidate, refresh the maximum.
      worst=beg
      for hh in range(beg+1,beg+r):
       if score[hh]>score[worst]:worst=hh
      if worst!=beg:
       a[worst],a[beg]=a[beg],a[worst];b[worst],b[beg]=b[beg],b[worst]
       tm[worst],tm[beg]=tm[beg],tm[worst];val[worst],val[beg]=val[beg],val[worst]
       score[worst],score[beg]=score[beg],score[worst];w[worst],w[beg]=w[beg],w[worst]
       prev[worst],prev[beg]=prev[beg],prev[worst];step[worst],step[beg]=step[beg],step[worst]
 path=np.zeros(n+2,np.int32);cnt=0
 if st>=0:
  path[0]=fin;cnt=1
  while st:
   path[cnt]=step[st];cnt+=1;st=prev[st]
 return best,path[:cnt][::-1],tests,updates
def candidate(D,z,desc,width,beam,span,alpha,gamma,rng,reach=14.,extra=10,noise=1.):
 k,l,r,x,y,t0,t1,row,old,base,last,left=desc
 if len(old)>121:return 0.,None,None,0,0,0
 free=np.flatnonzero(z[-N:]>.5)+1
 clock=z[K*D['stride']:K*D['stride']+N+2]
 road,fly,load,due,fee,pen,permit=[D[h]for h in ('road','fly','demand','due','fee','pen','permit')]
 early=t0+D['dist'][x,free]*.81
 profit=pen[free]-fee[free]*np.maximum(0.,early-due[free])
 p=D['paths'][k][l:r+1]
 distance=road[free[:,None],p[:-1]]
 near=distance.min(1)
 late=np.maximum(0.,clock[p[:-1]]+distance*.65-due[free,None])*fee[free,None]
 merit=np.minimum((distance+.14*late).min(1),near+.08*(pen[free]-profit))-.115*pen[free]+noise*rng.gumbel(size=len(free))
 rank=np.argsort(merit)
 more=[u for u in rank if profit[u]>-5. and near[u]<reach+2.][:min(126-len(old),width)]
 ids=np.array([x,*old,*free[more],y],np.int32)
 cap=min(len(ids)-2,len(old)+extra)
 if not cap:return 0.,None,None,0,0,0
 q,starts=arcs(ids,road,fly,due,fee,pen,permit,span,reach)
 stamps=np.r_[t0,np.sort(clock[old]),t1]
 oldtime=np.r_[stamps,stamps[-1]+np.arange(1,extra+1)*1.75]
 delay=clock[old]-due[old];weights=fee[old]*(delay>0.)
 slopes=np.r_[np.cumsum(weights[np.argsort(clock[old])][::-1])[::-1],np.zeros(extra+2)]
 if len(row) and row[0,0]<0.:slopes+=row[np.searchsorted(row[:,0],0.)-1,1]
 slopes+=.35
 best,path,tests,updates=search(ids,q,starts,t0,t1,row,pen,load,left,base,last,49. if y==N+1 else 12.,14.,beam,cap,D['dist'][ids,y],oldtime,slopes,alpha,gamma)
 if not len(path):return 0.,None,None,tests,updates,len(ids)
 f={};pp=[x]
 for j in path:
  idx,_,_,_,a,b,m=q[j,:7].astype(int)
  if m:f[pp[-1]]=(ids[m],ids[idx])
  if a:pp.append(ids[a])
  if b:pp.append(ids[b])
  pp.append(ids[idx])
 return base-best,np.asarray(pp),f,tests,updates,len(ids)
def install(D,z,v,desc,result,out):
 gain,pp,f,tests,updates,n=result
 k,l,r=desc[:3];p=D['paths'][k]
 if gain>1.e-6:
  D['modes'][k]={i:w for i,w in D['modes'][k].items()if i not in set(p[l:r])}
  D['modes'][k].update(f);D['paths'][k]=np.r_[p[:l],pp,p[r+1:]]
  new,zz=encode(D,D['modes']);assert abs(v-gain-new)<1.e-5,(v,gain,new)
  v,z=new,zz;save(D,z,v,out)
 return v,z
def run(path,out='tail161',seconds=120,seed=161202):
 now=time.time();rng=np.random.default_rng(int(seed));D=prepare(start(path));v,z=encode(D,D['modes']);first=v
 for it in range(120):
  for k in rng.permutation(K):
   if time.time()-now>float(seconds):break
   p=D['paths'][k];f=D['modes'][k];active=idle(p,f)
   d=[8,13,19,25,32,40,25,13,45,21,31,50][it%12]
   l=active[-min(len(active),d+1)];r=len(p)-1
   desc=describe(D,z,k,l,r)
   beam=48 if it%3==0 else 29
   result=candidate(D,z,desc,60,beam,2+int(it%4==1),[.83,1.15,1.59,.36][it%4],.8,rng,[14.,21.,11.5][it%3],11,rng.uniform(.4,2.))
   gain,pp,f,tests,updates,n=result
   print('tail',it,k,l,r,len(desc[8]),n,'tests',tests,updates,'gain',round(gain,5),'secs',round(time.time()-now,2),flush=True)
   v,z=install(D,z,v,desc,result,out)
  if time.time()-now>float(seconds):break
 print('done',first,v,flush=True)
if __name__=='__main__':run(*sys.argv[1:])
