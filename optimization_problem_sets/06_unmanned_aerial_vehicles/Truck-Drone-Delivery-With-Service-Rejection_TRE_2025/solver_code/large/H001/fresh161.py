from beam161 import *
from band161 import reroute
from anneal161 import light
def run(path,out='fresh161',seconds=54,seed=161203):
 now=time.time();rng=np.random.default_rng(int(seed));D=prepare(start(path));v,z=encode(D,D['modes']);first=v
 sessions=tests=updates=0
 for it in range(13):
  for k in [2,1,0]:
   if time.time()-now>float(seconds):break
   for W in [5,6,7]:
    result=reroute(D,z,k,rng,W,W,rng.uniform(.1,.9),2+int(W==6),105,14.,rng.uniform(.4,2.))
    if result is None:continue
    gain,p,f,n,b,m=result
    if gain>1.e-5:
     D['paths'][k]=p;D['modes'][k]=f
     w,y=encode(D,D['modes']);assert abs(w-v+gain)<1.e-5
     z=y;v=w;save(D,z,v,out)
   width=[6,8,5,10][it%4]
   cuts=idle(D['paths'][k],D['modes'][k])
   order=rng.permutation(cuts[:-1])
   for x in order:
    if time.time()-now>float(seconds):break
    p=D['paths'][k];f=D['modes'][k];active=idle(p,f)
    if x not in active or x>=len(p)-1:continue
    l=x;r=active[min(len(active)-1,active.index(x)+width)]
    desc=describe(D,z,k,l,r)
    beam=[24,20,36,27][it%4]
    result=candidate(D,z,desc,16,beam,2+int(it%4==2),rng.uniform(.88,1.12),.8,rng,11.,6,rng.uniform(.12,1.0))
    gain,pp,f,n,m,t=result
    tests+=n;updates+=m;sessions+=1
    v,z=install(D,z,v,desc,result,out)
   print('fresh',it,k,sessions,tests,updates,v,'secs',round(time.time()-now,2),flush=True)
  if time.time()-now>float(seconds):break
 print('done',first,v,flush=True)
if __name__=='__main__':run(*sys.argv[1:])