from pathlib import Path
import os,io,sys,json,subprocess,hashlib,time
os.environ.update(NUMBA_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1')
sys.dont_write_bytecode=True
import numpy as np
OUT=Path(__file__).resolve().parent
jobs=json.loads((OUT.parent/'jobs.json').read_bytes())
ROOT=OUT.parents[4]
pub=ROOT/'instances-results'
sys.path.insert(0,str(ROOT/'batch'))
def sha(raw):return hashlib.sha256(raw).hexdigest()
def data(PID):
    plan=json.loads((pub/'plan.json').read_bytes())
    assert plan['commit']=='3777c9c8aa21aefeff9da7438da43e9ed20718da'
    ref=jobs[PID]
    def fetch(k,field):
        key=ref['path'].rsplit('/',1)[0]+'/'+k
        info=plan['files'][key]
        raw=subprocess.run(['git','--git-dir='+str(pub/'origin.git'),'cat-file','blob',info['oid']],
              env={**os.environ,'GIT_NO_LAZY_FETCH':'1','GIT_ALLOW_PROTOCOL':'file'},check=True,stdout=subprocess.PIPE).stdout
        assert len(raw)==info['bytes'] and sha(raw)==info['sha256']==ref[field]
        return raw
    raw=fetch('instance.json','sha')
    z=fetch('data.npz','data')
    d=json.loads(raw)
    assert d['problem']==PID and d['case']=='H001' and d['array_sha256']==sha(z)
    with np.load(io.BytesIO(z),allow_pickle=False) as arr:
        a=dict(arr)
    rec=dict(problem=PID,case='large',commit=plan['commit'],input_sha256=sha(raw),array_sha256=sha(z),
             source_sha256=sha(Path(sys.argv[0]).read_bytes()),loader_sha256=sha(Path(__file__).read_bytes()),
             objective_sense=ref['sense'],origin='new_independent_solution')
    return d,a,rec
def certify(mod,d,a,rec,s):
    p=OUT/(d['problem']+'_solution.npz')
    np.savez_compressed(p,**s)
    with np.load(p,allow_pickle=False) as z:
        proof=mod.verify(d,a,dict(z))
    assert proof['passed'],proof
    rec.update(objective=proof['objective'],solution_sha256=sha(p.read_bytes()),verifier_sha256=sha(Path(mod.__file__).read_bytes()),verification=proof)
    return proof
def save(rec):
    (OUT/(rec['problem']+'_proof.json')).write_text(json.dumps(rec,ensure_ascii=False,indent=2,default=lambda x:x.item(),allow_nan=False),encoding='utf8')
    print(rec,flush=True)
