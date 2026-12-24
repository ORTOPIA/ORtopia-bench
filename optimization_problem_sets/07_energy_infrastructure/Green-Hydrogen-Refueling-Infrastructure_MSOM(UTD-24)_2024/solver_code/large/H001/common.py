import os
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMBA_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np, json, hashlib, pathlib, shutil, subprocess, sys, time, warnings
sys.dont_write_bytecode=True
P=pathlib.Path(__file__).resolve().parent
t=json.loads((P.parent/'tasks.json').read_text(encoding='utf-8-sig'))['P0034-large']
source=pathlib.Path(t['source'])
sha=lambda p: hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
registered='a4716cab328673d1ebc6cff935ff7dd8b0b301f15e90d3fa03110f7ebd1836a3'
inputs={f:sha(source/f) for f in ('instance.json','data.npz')}
assert list(inputs.values())==t['hashes']
d=json.loads((source/'instance.json').read_bytes())
assert d['case']=='H001' and d['array_sha256']==inputs['data.npz']
with np.load(source/'data.npz') as z:
    a={k:v.astype(np.int64) for k,v in z.items()}
n=len(a['site_cost']); idx=np.arange(n)
def strict(filename='candidate.json'):
    # Restore the omitted human-readable certificate field verbatim from the original generator.
    import ast
    tree=ast.parse((pathlib.Path(t['src'])/'hard'/'hydrogen34.py').read_text(encoding='utf-8-sig'))
    cert,=[node.value.value for node in ast.walk(tree) if isinstance(node,ast.keyword) and node.arg=='certificate']
    raw=json.dumps(dict(d,certificate=cert),sort_keys=True,indent=2).encode()
    assert hashlib.sha256(raw).hexdigest()==registered
    work=P/'registered'
    work.mkdir(exist_ok=True)
    if not (work/'instance.json').exists():(work/'instance.json').write_bytes(raw)
    assert sha(work/'instance.json')==registered
    if not (work/'data.npz').exists():shutil.copyfile(source/'data.npz',work/'data.npz')
    assert sha(work/'data.npz')==inputs['data.npz']
    cmd=[sys.executable,'-B',t['checker'],'--strict','--instance-file',str(work/'instance.json'),'--solution',str(P/filename)]
    env=dict(os.environ,TEMP=str(work),TMP=str(work))
    sub=subprocess.run(cmd,capture_output=True,env=env,cwd=P)
    assert sub.returncode==0
    report=json.loads(sub.stdout);assert report['passed'] and report['strict']
    return report
if __name__=='__main__':strict()
