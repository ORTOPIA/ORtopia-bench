"""Shared read-only input access, strict candidate acceptance and run161 checkpoints."""
from pathlib import Path
import os,sys
ROOT=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
os.environ['TMP']=os.environ['TEMP']=str(ROOT)
sys.path.insert(0,str(ROOT.parent))
from common import *
from datetime import datetime,timezone
import subprocess,tempfile
R=json.loads((HOME/'result.json').read_bytes())
def write(name,value):
    p=ROOT/name
    q=p.with_name(p.name+'.tmp')
    q.write_text(json.dumps(value,indent=2,ensure_ascii=False),encoding='utf8')
    for attempt in range(25):
        try:
            q.replace(p)
            return
        except PermissionError:
            time.sleep(.1)
    q.replace(p)
def checkpoint(**updates):
    p=ROOT/'progress.json'
    if p.exists():
        q=json.loads(p.read_bytes())
    else:
        q=dict(problem=task['id'],case=task['case'],hashes=hashes,lo=R['lo'],hi=R['hi'],
            lower_certificate='../segments.json',lower_verifier='../verify.py',lower_report='../verified.json',
            candidate='../candidate.json',candidate_sha256=R['candidate_sha256'],strict_report='../strict.json',
            strict_pass=True,incumbent_origin='run160, registered H001',history=[],trials=[],
            status='active',assumptions=R['assumptions'])
    q.update(updates)
    q['updated_utc']=datetime.now(timezone.utc).isoformat()
    q['width_pct']=100*(q['hi']-q['lo'])/q['hi']
    q['target_met']=q['width_pct']<1.
    q['lower']=q['lo'];q['upper']=q['hi']
    write('progress.json',q)
    return q
def state():
    return json.loads((ROOT/'progress.json').read_bytes())
def incumbent():
    s=state()
    p=ROOT/s['candidate']
    assert hashlib.sha256(p.read_bytes()).hexdigest()==s['candidate_sha256']
    w=np.array(json.loads(p.read_bytes())['decisions']['layout'],np.int64)
    assert abs(score(w)['objective']-s['hi'])<1e-7
    return w
def strict(p):
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        path=Path(tmp)/'verdict.json'
        env={**os.environ,'TEMP':tmp,'TMP':tmp}
        cmd=[sys.executable,'-B',task['checker'],'--strict','--scale','large','--instance-file',str(src/'instance.json'),'--solution',str(p),'--output',str(path)]
        subprocess.run(cmd,cwd=ROOT,env=env,check=True)
        r=json.loads(path.read_bytes())
    assert r['passed'] and r['strict'] and r['instance_sha256']==hashes[0]
    return r
def commit(w,alg):
    q=state()
    info=score(w)
    if info['objective']>=q['hi']-1e-8:return False
    tag='layout_%d'%round(info['objective']*10**8)
    p=ROOT/(tag+'.json')
    write(p.name,dict(decisions=dict(layout=w.tolist())))
    report=strict(p)
    assert abs(report['objective']-info['objective'])<1e-7
    assert report['objective']<q['hi']
    write(tag+'_strict.json',report)
    row=dict(candidate=p.name,candidate_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
             strict_report=tag+'_strict.json',strict_pass=True,hi=report['objective'],
             incumbent_origin=alg,components=info)
    checkpoint(**row,history=q['history']+[row])
    print('saved',tag,row['hi'],flush=True)
    return True
def note(name,**details):
    q=state()
    row=dict(name=name,utc=datetime.now(timezone.utc).isoformat(),**details)
    return checkpoint(trials=q['trials']+[row])
if __name__=='__main__':
    checkpoint(status='coding',algorithm='Multi-layer joint re-embedding of connected gate clusters. Enumerate feasible local assignments and optimize their temporal path.',
               next_round='Run single-threaded block search after the window releases its compute slot. Verify improvements against registered checker --strict before committing.')
    print(score(incumbent()))

