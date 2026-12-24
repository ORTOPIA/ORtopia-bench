from pathlib import Path as P
import sys,os,json,hashlib,base64,time
for key in ['OPENBLAS_NUM_THREADS','NUMBA_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS']:os.environ[key]='1'
here=P(__file__).resolve().parent;sys.path.insert(0,str(here.parent/'p145'))
from joint159 import *
def start(path):
 f=P(path)
 if f.suffix=='.json':
  data=json.loads(f.read_bytes())
  assert 'npz_base64'in data
  npz=here/('input_'+hashlib.sha256(f.read_bytes()).hexdigest()[:9]+'_160.npz')
  if not npz.exists():npz.write_bytes(base64.b64decode(data['npz_base64']))
  f=npz
 D=decode(f)
 check=verify(d,source.a,{'decisions':D['z']});assert check['passed']
 val,z=encode(D,D['modes'])
 assert abs(check['objective']-val)<1.e-5
 print('source',path,check,'value',val,flush=True)
 return D
def show(D):
 v,z=encode(D,D['modes'])
 clock=z[K*D['stride']:K*D['stride']+N+2];late=z[-N*2:-N]
 road,fly,load,fee,due,pen=[D[k]for k in ['road','fly','demand','fee','due','pen']]
 print('cost components reject',D['pen'][1:-1]@z[-N:],'late',D['fee'][1:-1]@late)
 free=z[-N:]>.5;miss=np.flatnonzero(free)+1
 for k,(p,f) in enumerate(zip(D['paths'],D['modes'])):
  idx={i:s for s,i in enumerate(p)}
  dt=clock[p[-2]]+road[p[-2],-1]
  for i,(m,t)in f.items():
   if t==N+1:dt=max(dt,clock[m]+fly[m,t])
  orders=np.array([*p[1:-1],*[m for m,y in f.values()]])
  spent=load[orders].sum()
  print('route',k,len(p)-2,'flights',len(f),'flight spans',np.bincount([idx[y]-idx[i]for i,(x,y)in f.items()]),'time',dt,'truck',road[p[:-1],p[1:]].sum(),'load',spent)
  print('late orders',sum(clock[orders]>due[orders]),'slope',fee[orders[clock[orders]>due[orders]]].sum(),'lateness cost',fee[orders]@np.maximum(0,clock[orders]-due[orders]))
 print('missing',len(miss),'price',np.percentile(pen[miss],[0,50,75,100]))
if __name__=='__main__':
 for p in sys.argv[1:]:
  D=start(p);show(D);del D
