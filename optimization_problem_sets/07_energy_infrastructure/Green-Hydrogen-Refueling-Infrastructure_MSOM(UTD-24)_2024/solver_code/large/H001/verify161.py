from pathlib import Path
import os, sys, json, time, hashlib, math
P=Path(__file__).resolve().parent
root=P.parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(root))
import common
common.P=P
from optimize import *
from fractions import Fraction
from datetime import datetime,timezone
from shutil import copyfile
old=json.loads((root/'result.json').read_bytes())
sys.path.insert(0,str(pathlib.Path(t['checker']).parents[1]/'feasibility_checker'))
from hydrogen34_verify import replay
def save(file,data):
    f=(P/file)
    tmp=f.with_suffix('.tmp')
    tmp.write_text(json.dumps(data,indent=2,ensure_ascii=False),encoding='utf8')
    tmp.replace(f)
def now():return datetime.now(timezone.utc).isoformat()
def reset():
    if (P/'progress.json').exists():return
    for f in ['candidate.json','strict.json']:copyfile(root/f,P/f)
    res=dict(old)
    res.update(run=161,baseline=[old['lower_bound'],old['upper_bound']],certificate='../proof.npz',proof='../proof.md',algorithm='Partial station freeze with continuous DC recourse, followed by integer flow repair and original registered replay.',verification=['python -B ../verify.py','python -B verify161.py'],next_plan='Vary supplier assignments, then release groups of openings using exact first-order changes of risk and coverage.',status='in_progress',updated_utc=now(),history=[])
    save('progress.json',res)
def read():return json.loads((P/'progress.json').read_bytes())
def log(tag,**kw):
    r=read();r['updated_utc']=now();r['history'].append(dict(stage=tag,utc=now(),**kw));save('progress.json',r)
def decisions():
    d=json.loads((P/'candidate.json').read_bytes())['decisions']
    return np.array(d['opened'],bool),np.array(d['producer'],int),np.array(d['angles'],int)
def verify(obj,strictmode=False):
    de=obj['decisions']
    with np.load(source/'data.npz') as z:
        trial=replay(d,dict(z),np.asarray(de['opened'],bool),np.asarray(de['producer'],np.int64),np.asarray(de['angles'],np.int64))
    exact=Fraction(*[int(v,16) for v in trial.pop('exact_objective_hex')])
    top=math.ceil(exact*10**6)/10**6
    if Fraction.from_float(top)<exact:top=math.nextafter(top,math.inf)
    assert Fraction.from_float(top)>=exact
    if strictmode:
        report=strict('candidate.json')
        assert report['objective']==float(exact) and report['instance_sha256']==registered
    return trial,top
def offer(obj,label):
    trial,top=verify(obj)
    print('replay',label,trial['objective'],flush=True)
    r=read()
    if top>=r['upper_bound']:
        log(label,value=trial['objective'],improved=False)
        return False
    save('trial.json',obj)
    report=strict('trial.json')
    assert report['objective']==trial['objective']
    save('candidate.json',obj);save('strict.json',report)
    r.update(upper_bound=top,hi=top,strict_candidate=report['objective'],strict_candidate_upper_bound=top,strict_candidate_replay=trial,candidate_sha256=sha(P/'candidate.json'),strict_report='strict.json',upper_source='candidate.json')
    r['width']=r['gap_percent']=100*(top-r['lower_bound'])/top
    r['upper_improvement']=r['baseline'][1]-top
    r['lower_improvement']=r['lower_bound']-r['baseline'][0]
    r['target_reached']=r['width']<1
    r['verified_candidate']='candidate.json'
    save('progress.json',r);log(label,value=trial['objective'],improved=True)
    return True
reset()
if __name__=='__main__':
    report,top=verify(json.loads((P/'candidate.json').read_bytes()),True)
    r=read()
    assert top==r['upper_bound'] and r['candidate_sha256']==sha(P/'candidate.json')==sha(P/r['verified_candidate'])
    print('verified',top,report)
