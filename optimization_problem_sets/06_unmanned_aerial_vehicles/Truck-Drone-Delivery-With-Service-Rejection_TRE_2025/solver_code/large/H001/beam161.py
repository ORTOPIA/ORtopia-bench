from tail161 import *
def run(path,out='beam161',seconds=120,seed=161202):
 now=time.time();rng=np.random.default_rng(int(seed));D=prepare(start(path));v,z=encode(D,D['modes']);first=v
 sessions=tests=updates=0
 for it in range(90):
  width=[7,12,5,16,10,20,8,13][it%8]
  trials=[(k,x)for k in range(K) for x in range(0,len(D['paths'][k])-2)]
  rng.shuffle(trials)
  for k,x in trials:
   if time.time()-now>float(seconds):break
   p=D['paths'][k];f=D['modes'][k];active=idle(p,f)
   if x not in active:continue
   l=x;r=active[min(len(active)-1,active.index(x)+width)]
   desc=describe(D,z,k,l,r)
   beam=[22,28,44,17][it%4]
   result=candidate(D,z,desc,20,beam,2+int(it%4==1),[.96,1.,1.31,.72][it%4],.75,rng,[10.,12.,9.][it%3],6,rng.uniform(.15,1.15))
   gain,pp,f,n,m,t=result
   tests+=n;updates+=m;sessions+=1
   v,z=install(D,z,v,desc,result,out)
  print('beam',it,width,sessions,tests,updates,v,'secs',round(time.time()-now,2),flush=True)
  if time.time()-now>float(seconds):break
 print('done',first,v,flush=True)
if __name__=='__main__':run(*sys.argv[1:])
