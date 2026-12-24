import os,sys
from pathlib import Path
dr=Path(__file__).resolve().parent
sys.path.insert(0,str(dr.parent))
from frozen101 import *
def solution(pid):
 plan=json.loads((pub/'plan.json').read_bytes())
 path=jobs[pid]['path']; assert plan['commit']==commit
 def fetch(name):
  file=plan['files'][path.rsplit('/',1)[0]+'/'+name]
  raw=subprocess.check_output(['git','--git-dir='+str(pub/'origin.git'),'cat-file','blob',file['oid']],env={**os.environ,'GIT_NO_LAZY_FETCH':'1','GIT_ALLOW_PROTOCOL':'file'})
  assert sha(raw)==file['sha256']
  return raw
 rec=fetch('solution.json');assert sha(rec)==jobs[pid]['original']['solution_sha256']
 t=json.loads(rec)
 raw=fetch('solution.npz');assert sha(raw)==t['solution_sha256']
 with np.load(io.BytesIO(raw),allow_pickle=False)as src:sol=dict(src)
 return sol
def save_result(pid,lower,upper,exact,method,note,**other):
 cf=dr/(pid+'.json');summary=dr/'results.json'
 r=dict(lower=lower,upper=upper,exact=exact,method=method,evidence=cf.name,note=note)
 cf.write_text(json.dumps(dict(problem=pid,**r,input_sha256=jobs[pid]['sha'],array_sha256=jobs[pid]['data'],**other),ensure_ascii=False,indent=2,default=lambda v:v.item()),encoding='utf8')
 d=json.loads(summary.read_bytes()) if summary.exists()else{}
 d[pid]=r;summary.write_text(json.dumps(d,ensure_ascii=False,indent=2),encoding='utf8')
 print(pid,r,flush=True)
