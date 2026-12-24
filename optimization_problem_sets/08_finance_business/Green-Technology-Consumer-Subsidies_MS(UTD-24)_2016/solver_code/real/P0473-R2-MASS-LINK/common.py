"""Shared only by this proof run. Inputs and accepted points are bound to frozen instance files."""
import os,sys,time,json,math,hashlib,subprocess,uuid
from pathlib import Path
ROOT=Path(__file__).resolve().parent
PID=os.environ['PID']
CASE=ROOT/'stage'/PID
OUT=ROOT/'runs'/PID
def read(path):return json.loads(Path(path).read_bytes())
DUE=float(os.environ.get('DEADLINE',str(time.time()+3600)))
def remaining():return max(0.,DUE-time.time())
def write_doc(path,val):
    path=Path(path);q=path.with_name('.'+str(uuid.uuid4())+'.tmp')
    q.write_bytes((json.dumps(val,allow_nan=False,ensure_ascii=False,separators=(',',':'))+'\n').encode())
    for i in range(100):
        try:os.replace(q,path);return
        except PermissionError:time.sleep(.02)
    os.replace(q,path)
def record(kind,**kw):pass
META=read(ROOT/'stage/index.json')[PID]
SIGN=1 if META['sense']=='max' else -1
def incumbent():
    return read(OUT/read(OUT/'result.json')['point']) if (OUT/'result.json').exists() else read(CASE/'example.json')
def gapinfo():
    return read(OUT/'result.json')
def commit(s):
    s['lower']=s['value'] if SIGN>0 else s['other']
    s['upper']=s['other']if SIGN>0 else s['value']
    s['relative_gap']=(s['upper']-s['lower'])/max(1e-20,abs(s['value']))
    s['modified']=time.time()
    write_doc(OUT/'result.json',s)
def initial():
    src=CASE/'example.json'
    if hashlib.sha256(src.read_bytes()).hexdigest()!=META['solution_sha256'] or hashlib.sha256((CASE/'public/instance.json').read_bytes()).hexdigest()!=META['instance_sha256']:raise ValueError('frozen case changed')
    other=META['bound'];kind='recorded-complete-model'
    if other is None:other=0.
    if not META['bound']:kind='nonnegative-cost'
    (OUT/'start.json').write_bytes(src.read_bytes())
    commit(dict(pid=PID,sense=META['sense'],point='start.json',value=META['objective'],solution_tag='verified R2 incumbent',other=other,bound_tag=kind,bound_detail=META['method'] if META['bound'] else kind,instance_sha256=META['instance_sha256']))
    record('initialized',value=META['objective'],other=other)
def submit(full_solution_dict,tag):
    a=full_solution_dict
    if set(a)&{'problem_id','instance_id','instance_sha256'}==set():
        a=dict(a,problem_id=PID,instance_id=META['instance_id'],instance_sha256=META['instance_sha256'])
    fn='point-'+uuid.uuid4().hex[:12]+'.json';f=OUT/fn;write_doc(f,a)
    if remaining()<.2:return False
    r=subprocess.run([sys.executable,'-B',str(CASE/'check.py'),str(f)],capture_output=True,timeout=max(.2,min(remaining(),200)),cwd=OUT)
    try:v=json.loads(r.stdout)
    except Exception:raise RuntimeError('checker: '+str(r.stderr[-300:]))
    if r.returncode or not v.get('feasible') or v.get('instance_sha256')!=META['instance_sha256'] or not math.isfinite(v.get('objective',float('nan'))):
        record('rejected',tag=tag,message=str(v)[:400]);f.unlink(missing_ok=True);return False
    x=v['objective'];s=gapinfo()
    if SIGN*(x-s['other'])>max(1e-8,1e-10*abs(x)):raise ValueError(('bounds crossed',x,s['other']))
    improved=SIGN*(x-s['value'])>0 and remaining()>0
    if improved:
        s.update(point=fn,value=x,solution_tag=tag);commit(s)
    else:f.unlink(missing_ok=True)
    record('solution',tag=tag,objective=x,improved=improved)
    return improved
def bound(number,tag,description,proof=None):
    b=float(number);s=gapinfo()
    if not math.isfinite(b) or SIGN*(b-s['value'])< -1e-9:raise ValueError(('bounds crossed',s['value'],b))
    improvement=SIGN*(s['other']-b)>0 and remaining()>0
    evidence='bound-'+uuid.uuid4().hex[:12]+'.json'
    write_doc(OUT/evidence,dict(number=b,tag=tag,description=description,proof=proof))
    if improvement:
        s.update(other=b,bound_tag=tag,bound_detail=description,proof=evidence);commit(s)
    record('bound',tag=tag,value=b,improved=improvement,evidence=evidence)
    return improvement

