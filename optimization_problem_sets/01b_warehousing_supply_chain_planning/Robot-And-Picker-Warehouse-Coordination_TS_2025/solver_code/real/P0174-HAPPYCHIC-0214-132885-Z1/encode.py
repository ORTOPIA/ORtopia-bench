from dispatch import *
import subprocess,tempfile,base64
def data(g):
 assert g.shape==(N,) and min(g)>=0 and max(g)<R
 return np.array([np.sum(dem[g==i],axis=0)for i in range(R)])
def encode(g,pid,served):
 qt=data(g);dec={}
 ids=np.arange(1,N+1)
 rb=np.argsort(np.argsort(np.bincount(g,weights=ids,minlength=R)))+1
 pb=np.argsort(np.argsort(np.bincount(pid[1:-1],weights=np.arange(1,S+1),minlength=P)))+1
 rb=[f'R{z}' for z in rb];pb=[f'P{z}' for z in pb];ss=['__start']+[f'S{z}'for z in range(1,S+1)]+['__end']
 def add(key,args,v):
  if v:dec[key+'['+','.join(args)+']']=int(v)
 def route(key,unit,arr):
  ret=['__start']+arr+['__end']
  for idx,(a,b) in enumerate(zip(ret,ret[1:]),1):
   add(key,[unit,a,b],1);add(key+'_order',[unit,b],idx)
 for i,z in enumerate(g):add('alpha',[f'O{i+1}',rb[z]],1)
 rlast=np.zeros(R,int);plast=np.zeros(P,int);rt=np.zeros(R,int);pt=np.zeros(P,int)
 vis=[[]for _ in range(R)]
 for s in range(1,S+1):
  j=pid[s]
  add('gamma',[pb[j],ss[s]],1)
  t=pt[j]+D[plast[j],s]
  add('theta',[pb[j],ss[s]],t)
  chosen=[i for i in served[s] if i>=0]
  assert chosen and len(set(chosen))==len(chosen)
  route('sigma',ss[s],[rb[i]for i in chosen])
  for i in chosen:
   arr=rt[i]+D[rlast[i],s]
   add('epsilon',[rb[i],ss[s]],arr);add('beta',[rb[i],ss[s]],1)
   t=max(t,arr);add('rho',[rb[i],ss[s]],t);vis[i].append(ss[s])
   for k in np.flatnonzero((qt[i]>0)&(sku==s)):
    key=[rb[i],ss[s],f'U{k+1}'];add('mu',key,1);add('quantity',key,qt[i,k]);t+=H
   rt[i]=t;rlast[i]=s
  pt[j]=t;plast[j]=s
 for j in range(P):
  route('varepsilon',pb[j],[ss[s]for s in range(1,S+1)if pid[s]==j])
  add('theta',[pb[j],'__end'],pt[j]+D[plast[j],-1])
 for i in range(R):
  route('delta',rb[i],vis[i]);rt[i]+=D[rlast[i],-1]
  add('epsilon',[rb[i],'__end'],rt[i])
 dec['makespan']=int(max(rt))
 return dict(problem_id='P0174',instance_sha256=hashlib.sha256((p/'instance.json').read_bytes()).hexdigest(),decisions=dec)
def check(f):
 z=np.load(f)
 if 'pid'in z:which=z['pid'];served=z['served']
 else:which,served=calc(z['g'],z['mode'],z['ties'])[5:7]
 v=encode(z['g'],which,served);assert v['decisions']['makespan']==z['objective']
 original=W.parents[1]/'../../base/P0174/solver_code/check_feasibility.py'
 ck=W/'solver_code/check_feasibility.py' if (W/'solver_code/check_feasibility.py').exists() else original
 f=f.with_suffix('.json');f.write_text(json.dumps(v,separators=(',',':')),encoding='utf8')
 r=subprocess.run([sys.executable,'-B',str(ck),'--scale','real','--case',d['case_id'],'--strict','--instance-file',str(p/'instance.json'),'--solution',str(f)],capture_output=True)
 print(f.name,r.returncode,r.stdout[:415],r.stderr[-360:],flush=True)
 assert r.returncode==0
 b=json.loads(r.stdout);assert b['passed'] and b['strict'] and (b.get('objective')or b.get('value'))==v['decisions']['makespan']
 f.with_suffix('.public').write_bytes(r.stdout)
if __name__=='__main__':
 check(W/sys.argv[1] if len(sys.argv)>1 else min(W.glob('anneal-*.npz')))
