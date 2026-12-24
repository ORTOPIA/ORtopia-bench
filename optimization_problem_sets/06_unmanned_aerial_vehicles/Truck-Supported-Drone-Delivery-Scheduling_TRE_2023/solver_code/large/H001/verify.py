"""Recompute a P0189-large upper bound and replay the original, unmodified checker."""
import sys, os, json, subprocess, hashlib, base64, io
from pathlib import Path
for name in 'OMP_NUM_THREADS OPENBLAS_NUM_THREADS MKL_NUM_THREADS BLIS_NUM_THREADS NUMBA_NUM_THREADS NUMEXPR_NUM_THREADS'.split():os.environ[name]='1'
os.environ['PYTHONDONTWRITEBYTECODE']='1'
ROOT=Path(__file__).resolve().parent
for name in ['TMP','TEMP','TMPDIR']:os.environ[name]=str(ROOT)
import numpy as np
TASK=json.loads((ROOT.parents[2]/'tasks.json').read_bytes())['P0189-large']
HASHES=['9aa5e48f6d529a6adb60ffc1f3ce61c1ae3edf4e0e1cf0f3955fddb8f829f84c','cbe7192a49143701f1756cafdd136a330377cb2909526f9de2d95f5d4575e982']
SOURCE=Path(TASK['source'])
ORIG=Path(TASK['round23'])/'theory159/p189'
def load():
    for name,h in zip(['instance.json','data.npz'],HASHES):
        assert hashlib.sha256((SOURCE/name).read_bytes()).hexdigest()==h
    return json.loads((SOURCE/'instance.json').read_bytes()),dict(np.load(SOURCE/'data.npz',allow_pickle=False))
def readfile(path):
    return dict(np.load(io.BytesIO(base64.b64decode(json.loads(path.read_bytes())['npz_base64'])),allow_pickle=False))
def replay(path):
    d,a=load()
    cmd=[sys.executable,'-B',str(TASK['checker']),'--scale','large','--case','H001','--strict','--instance-file',str(SOURCE/'instance.json'),'--solution',str(path)]
    p=subprocess.run(cmd,cwd=ROOT,capture_output=True,text=True)
    assert p.returncode==0,(p.stdout,p.stderr)
    strict=json.loads(p.stdout)
    assert strict['strict'] and strict['passed'] and strict['instance_sha256']==HASHES[0]
    z=readfile(path)
    teams=[]
    for k in range(d['teams']):
        use=z['truck']==k
        arcs=dict(zip(z['tail'][use],z['head'][use]))
        seq=[0]
        while seq[-1] in arcs:seq.append(arcs.pop(seq[-1]))
        assert seq[-1]==1006 and not arcs
        late=road=flight=0.
        send=z['send'][:,z['send'][0]==k].T
        get=z['get'][:,z['get'][0]==k].T
        land={int(c):int(v)+1 for _,_,v,c in get}
        launch={int(c):int(v) for _,_,v,c in send}
        t={0:0.}
        for u,v in zip(seq,seq[1:]):
            xy=a['road'][u]-a['road'][v]
            tr=8*(np.linalg.norm(xy)+.28*abs(xy).sum())
            road+=tr
            t[v]=t[u]+tr
            for c in land:
                if land[c]!=v:continue
                w=launch[c]
                fi=.08+4.1*np.linalg.norm(a['road'][w]-a['home'][c])
                fo=.08+4.1*np.linalg.norm(a['road'][v]-a['home'][c])
                t[v]=max(t[v],t[w]+fi+fo)
                flight+=fi+fo
                late+=max(0,t[w]+fi-a['due'][c])
        teams.append(dict(legs=len(seq)-1,load=int(a['demand'][list(launch)].sum()),orders=len(launch),truck=road*d['truck_cost'],air=flight*d['air_cost'],late=late*d['late_cost'],open=d['open_cost'],finish=t[seq[-1]]))
    obj=sum(sum(x[y]for y in ['truck','air','late','open']) for x in teams)
    assert abs(obj-strict['objective'])<1e-7
    return dict(strict=strict,teams=teams,recomputed=obj,sha256=hashlib.sha256(path.read_bytes()).hexdigest())
def dump(name,x):
    f=ROOT/name
    temp=f.with_suffix('.tmp')
    temp.write_text(json.dumps(x,indent=2,ensure_ascii=False),encoding='utf8')
    temp.replace(f)

INHERITED=ROOT.parents[1]/'primal/candidate.json'
def write_stage(file):
    temp=ROOT/'candidate.new'
    temp.write_bytes(file.read_bytes())
    temp.replace(ROOT/'candidate.json')
def record(path,method,seed,rid,confirm=None):
    detail=confirm or replay(path)
    data=dict(id='P0189-large',case='H001',sense='min',input_hashes=HASHES,upper_bound=detail['strict']['objective'],solution='candidate.json',verification='python -B verify.py',scope='Complete feasible upper bound only. Exact registered H001 with all 138 customers. No optimality or lower bound claimed.',method=method,seed=seed,run=rid,**detail)
    write_stage(path)
    dump('strict.json',detail['strict'])
    dump('result.json',data)
    return data['upper_bound']
def baseline():
    if not (ROOT/'candidate.json').exists():
        assert hashlib.sha256(INHERITED.read_bytes()).hexdigest()=='9392839395cb4f768b1d9b310352723edc6e631b6f00e28c3571bf3dba024905'
        record(INHERITED,'strict inherited A160',0,'baseline')
    return json.loads((ROOT/'result.json').read_bytes())['upper_bound']
def save(sol,method,seed,rid):
    mem=io.BytesIO()
    np.savez_compressed(mem,**sol)
    stage=ROOT/'pending.json'
    stage.write_text(json.dumps(dict(npz_base64=base64.b64encode(mem.getvalue()).decode('ascii'))),encoding='ascii')
    detail=replay(stage)
    cur=baseline()
    if detail['strict']['objective']<cur-1e-9:
        cur=record(stage,method,seed,rid,detail)
    return cur
if __name__=='__main__':
    if '--baseline' in sys.argv:print(baseline())
    else:
        R=ROOT/'archive'/sys.argv[1] if len(sys.argv)>1 else ROOT
        cert=json.loads((R/'result.json').read_bytes())
        rep=replay(R/cert['solution'])
        assert rep['sha256']==cert['sha256'] and abs(rep['strict']['objective']-cert['upper_bound'])<1e-7
        assert cert['input_hashes']==HASHES
        print(json.dumps(rep,indent=2))


