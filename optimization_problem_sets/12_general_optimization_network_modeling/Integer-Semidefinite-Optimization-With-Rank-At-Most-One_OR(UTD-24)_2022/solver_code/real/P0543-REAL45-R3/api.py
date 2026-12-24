import os,sys,time,json,hashlib,math,collections,itertools,gzip,shutil
from pathlib import Path
from fractions import Fraction
ROOT=Path(__file__).resolve().parent
DATA=ROOT.parent/'REAL45-Rebuild-1218'/'release'
PID=os.environ['PID']
CASE=Path(os.environ['REAL_CASE'])
OUT=Path(os.environ['REAL_OUT'])
STOP=float(os.environ['DEADLINE'])
START=time.time()
def left():return max(0,STOP-time.time())
def read(p):return json.loads(Path(p).read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
def clean(o):
 if isinstance(o,Fraction):return str(o)
 if isinstance(o,Path):return str(o)
 if hasattr(o,'tolist'):return o.tolist()
 if hasattr(o,'item'):return o.item()
 if isinstance(o,set):return sorted(o)
 raise TypeError(str(type(o)))
def dump(obj):return (json.dumps(obj,ensure_ascii=False,allow_nan=False,default=clean,separators=(',',':'))+'\n').encode()
def write(path,b):
 path=Path(path);tmp=path.with_suffix(path.suffix+'.'+str(os.getpid())+'.part')
 tmp.write_bytes(b)
 for _ in range(8):
  try:os.replace(tmp,path);return
  except PermissionError:time.sleep(.05)
 os.replace(tmp,path)
meta={'sha256':os.environ['REAL_SHA']}
assert sha((CASE/'instance.json').read_bytes())==meta['sha256']
def warm():
 p=ROOT/'warm'/(PID+'.json.gz')
 a=json.loads(gzip.decompress(p.read_bytes()))
 assert a['instance_sha256']==meta['sha256'] and a['problem_id']==PID
 return a['decisions']
x=read(CASE/'instance.json')
def save(sense,value,decisions,bound=None,proof=False,method='',checks=None):
 assert sense in ('min','max'),sense
 assert isinstance(decisions,dict) and len(decisions)>0,'supply a decision dictionary'
 value=float(value)
 assert math.isfinite(value)
 if bound is None and proof:bound=value
 sign=1 if sense=='min' else -1
 if bound is not None:
  bound=float(bound);assert math.isfinite(bound)
  assert sign*(value-bound)>=-1e-6*max(1,abs(value)),(value,bound)
  if sign*(value-bound)<0:bound=value
 path=OUT/'best.json'
 old=read(path)if path.exists()else {}
 if old:
  assert old['sense']==sense
  if old['proof']:return
  if old['bound'] is not None and (bound is None or sign*(old['bound']-bound)>0):bound=old['bound']
 if old and sign*(value-old['value'])>1e-10:
  proof=False
  if bound==old['bound']:return
  value=old['value'];name=old['file'];dg=old['decision_sha256'];checks=old['checks'];method=old['method']+' + strengthened bound'
 else:
  decision=dump(dict(problem_id=PID,instance_sha256=meta['sha256'],decisions=decisions))
  dg=sha(decision);name='solution-'+dg[:16]+'.json.gz'
  if not (OUT/name).exists():write(OUT/name,gzip.compress(decision,compresslevel=2,mtime=0))
 lower,upper=(bound,value)if sign==1 else(value,bound)
 now=time.time()
 if now>STOP:raise TimeoutError(PID)
 gap=None if bound is None else abs(value-bound)/max(1e-12,abs(value))
 if bound is not None:assert sign*(value-bound)>=-1e-6*max(1,abs(value)),(value,bound)
 proof=proof and gap is not None and gap<=1e-9;assert not proof or gap<=1e-6,(gap,value,bound)
 o=dict(pid=PID,sense=sense,value=value,bound=bound,lower=lower,upper=upper,gap=gap,proof=bool(proof),method=method,checks=checks or {},file=name,decision_sha256=dg,instance_sha256=meta['sha256'])
 data=dump(o);write(path,data)
 dec=json.loads(gzip.decompress((OUT/name).read_bytes()))
 assert dec['instance_sha256']==meta['sha256']
 record=dict(problem_id=PID,instance_sha256=meta['sha256'],sense=sense,objective=value,lower_bound=lower,upper_bound=upper,decisions=dec['decisions'],method=method,proof=bool(proof))
 write(Path(os.environ['REAL_FILE']),dump(record))
def model(name='r3'):
 import gurobipy as gp
 m=gp.Model(name)
 m.Params.Threads=1;m.Params.TimeLimit=max(0,left()-6);m.Params.MIPGap=0;m.Params.NodefileStart=.25;m.Params.NodefileDir=str(OUT)
 m.Params.DisplayInterval=60;m.Params.SoftMemLimit=3.4
 return m

