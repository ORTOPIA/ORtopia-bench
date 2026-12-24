from pathlib import Path
import json,sys,time,os,io,hashlib,subprocess,importlib
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[key]='1'
import numpy as np
from fractions import Fraction as F
here=Path(__file__).resolve().parent
ROOT=here.parents[3]
pub=ROOT/'instances-results'
batch=ROOT/'batch'
if (here/'batch').exists():batch=here/'batch'
sys.path.insert(0,str(batch))
jobs=json.loads((here/'jobs.json').read_bytes())
sha=lambda b:hashlib.sha256(b).hexdigest()
commit='3777c9c8aa21aefeff9da7438da43e9ed20718da'
def load(pid):
 j=jobs[pid]
 def get(k,expected):
  portable=here/'inputs'/pid/k
  if portable.exists():raw=portable.read_bytes()
  else:
   plan=json.loads((pub/'plan.json').read_bytes())
   assert plan['commit']==commit
   name=j['path'].rsplit('/',1)[0]+'/'+k
   info=plan['files'][name]
   assert info['sha256']==expected
   raw=subprocess.check_output(['git','--git-dir='+str(pub/'origin.git'),'cat-file','blob',info['oid']],env={**os.environ,'GIT_NO_LAZY_FETCH':'1','GIT_ALLOW_PROTOCOL':'file'})
  if sha(raw)!=expected and raw.startswith(b'version https://git-lfs.github.com/spec/v1'):
   assert ('oid sha256:'+expected).encode() in raw
   raw=(pub/'origin.git'/'lfs'/'objects'/expected[:2]/expected[2:4]/expected).read_bytes()
  assert sha(raw)==expected
  return raw
 d=json.loads(get('instance.json',j['sha']))
 assert d['problem']==pid and d['array_sha256']==j['data'] and d['case']==j['case']
 with np.load(io.BytesIO(get('data.npz',j['data'])),allow_pickle=False) as src:a=dict(src)
 return d,a
def folder(pid):
 p=Path.cwd()/pid;p.mkdir(exist_ok=True);return p
def save(pid,d,a,sol,record,check=True):
 dr=folder(pid)
 rec=dict(problem=pid,git=commit,input_sha256=jobs[pid]['sha'],data_sha256=jobs[pid]['data'],sense=jobs[pid]['sense'],historical_best=jobs[pid]['best'],old_bound=jobs[pid]['bound'],**record)
 if sol is not None:
  p=dr/'solution.npz';np.savez_compressed(p,**sol)
  rec['solution_sha256']=sha(p.read_bytes())
  if check:
   m=importlib.import_module(jobs[pid]['mod'])
   with np.load(p,allow_pickle=False) as ser:result=m.verify(d,a,dict(ser))
   print('replay',result,flush=True);assert result['passed']
   rec['verification']=result;rec['verifier_sha256']=sha(Path(m.__file__).read_bytes())
 op=dr/'certificate.json'
 op.write_text(json.dumps(rec,indent=2,ensure_ascii=False,default=lambda x:x.item(),allow_nan=False),encoding='utf8')
 print('saved',pid,rec.get('lower'),rec.get('upper'),flush=True)
 return rec
