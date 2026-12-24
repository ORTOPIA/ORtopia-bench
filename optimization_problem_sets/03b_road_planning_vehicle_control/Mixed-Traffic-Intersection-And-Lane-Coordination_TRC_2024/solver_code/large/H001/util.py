from pathlib import Path
import sys,os
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from frozen101 import *
from fractions import Fraction as F
def archive(pid,k='solution.json'):
 j=jobs[pid];plan=json.loads((pub/'plan.json').read_bytes())
 name=j['path'].rsplit('/',1)[0]+'/'+k
 if name not in plan['files']:return [s.rsplit('/',1)[-1]for s in plan['files'] if s.startswith(name.rsplit('/',1)[0]+'/')]
 info=plan['files'][name]
 raw=subprocess.check_output(['git','--git-dir='+str(pub/'origin.git'),'cat-file','blob',info['oid']],env={**os.environ,'GIT_NO_LAZY_FETCH':'1','GIT_ALLOW_PROTOCOL':'file'})
 assert sha(raw)==info['sha256']
 return json.loads(raw) if k.endswith('.json') else dict(np.load(io.BytesIO(raw),allow_pickle=False))
