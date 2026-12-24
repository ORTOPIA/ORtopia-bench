from pathlib import Path
import os, sys, json, io, hashlib, importlib, subprocess, time, math
from fractions import Fraction as F
for key in ['OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS']:
    os.environ[key]='1'
import numpy as np
D=Path(__file__).resolve().parent
ROOT=D.parents[4]
sys.path.insert(0,str(ROOT/'batch'))
pub=ROOT/'instances-results'
jobs=json.loads((D.parent/'jobs.json').read_bytes())
def sha(buf):return hashlib.sha256(buf).hexdigest()
def data(pid):
    rec=jobs[pid]
    plan=json.loads((pub/'plan.json').read_bytes())
    assert plan['commit']=='3777c9c8aa21aefeff9da7438da43e9ed20718da'
    def get(name,h):
        info=plan['files'][rec['path'].rsplit('/',1)[0]+'/'+name]
        raw=subprocess.check_output(['git','--git-dir='+str(pub/'origin.git'),'cat-file','blob',info['oid']],env={**os.environ,'GIT_NO_LAZY_FETCH':'1','GIT_ALLOW_PROTOCOL':'file'})
        assert sha(raw)==h==info['sha256'] and len(raw)==info['bytes']
        return raw
    d=json.loads(get('instance.json',rec['sha']))
    assert d['problem']==pid and d['array_sha256']==rec['data']
    with np.load(io.BytesIO(get('data.npz',rec['data'])),allow_pickle=False) as ar:
        a=dict(ar)
    m=importlib.import_module(rec['mod'])
    return d,a,m
def write(pid,cert,solution=None):
    rec=jobs[pid]
    path=D/pid
    path.mkdir(exist_ok=True)
    ver=ROOT/'batch'/(rec['mod']+'.py')
    cert.update(problem=pid,commit='3777c9c8aa21aefeff9da7438da43e9ed20718da',input_sha256=rec['sha'],array_sha256=rec['data'],script_sha256=sha(Path(sys.argv[0]).read_bytes()),verifier_sha256=sha(ver.read_bytes()))
    if solution is not None:
        np.savez_compressed(path/'solution.npz',**solution)
        cert['solution_sha256']=sha((path/'solution.npz').read_bytes())
        d,a,m=data(pid)
        with np.load(path/'solution.npz',allow_pickle=False) as ar:
            replay=m.verify(d,a,dict(ar))
        assert replay['passed']
        cert['verification']=replay
    print(json.dumps(cert,ensure_ascii=False,allow_nan=False),flush=True)
    (path/'certificate.json').write_text(json.dumps(cert,ensure_ascii=False,allow_nan=False,indent=2),encoding='utf-8')
