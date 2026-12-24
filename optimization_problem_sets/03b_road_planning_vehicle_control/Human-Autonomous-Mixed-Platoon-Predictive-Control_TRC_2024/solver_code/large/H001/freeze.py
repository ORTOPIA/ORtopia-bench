from pathlib import Path
import os,io,sys,json,subprocess,hashlib,time
os.environ.update(NUMBA_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1')
sys.dont_write_bytecode=True
import numpy as np
from numba import njit
out=Path(__file__).resolve().parent
root=out.parents[4]
pub=root/'instances-results'
sys.path.insert(0,str(root/'batch'))
def sha(raw):return hashlib.sha256(raw).hexdigest()
def read(i):
    pid='P%04d'%i
    meta=json.loads((out.parent/'jobs.json').read_bytes())[pid]
    plan=json.loads((pub/'plan.json').read_bytes())
    assert plan['commit']=='3777c9c8aa21aefeff9da7438da43e9ed20718da'
    def fetch(k,field):
        key=meta['path'].rsplit('/',1)[0]+'/'+k
        info=plan['files'][key]
        raw=subprocess.run(['git','--git-dir='+str(pub/'origin.git'),'cat-file','blob',info['oid']],
              env={**os.environ,'GIT_NO_LAZY_FETCH':'1','GIT_ALLOW_PROTOCOL':'file'},check=True,stdout=subprocess.PIPE).stdout
        assert len(raw)==info['bytes'] and sha(raw)==info['sha256']==meta[field]
        return raw
    raw=fetch('instance.json','sha')
    z=fetch('data.npz','data')
    d=json.loads(raw)
    assert d['problem']==pid and d['case']==('H002' if i==468 else 'H001') and d['array_sha256']==sha(z)
    with np.load(io.BytesIO(z),allow_pickle=False) as arr:
        a=dict(arr)
    rec=dict(problem=pid,case='large',commit=plan['commit'],input_sha256=sha(raw),array_sha256=sha(z),objective_sense=meta['sense'],old_best=meta['best'],old_bound=meta['bound'])
    return d,a,rec
