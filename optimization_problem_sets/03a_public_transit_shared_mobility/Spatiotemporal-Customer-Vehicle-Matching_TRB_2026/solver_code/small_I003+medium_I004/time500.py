from pathlib import Path
import os,sys,hashlib,json,time
here=Path(__file__).resolve().parent
root=Path(os.environ['OR_ROOT'])
sys.path[:0]=[str(here),str(root/'late')]
import refine500pl as mod
name,ip,dst,secs=sys.argv[1:]
assert name in {'P0500-small','P0500-medium','P0500-large'}
j=json.loads((root/'jobs.json').read_bytes())[name]
p=Path(ip)
assert hashlib.sha256(p.read_bytes()).hexdigest()==j['sha'][0]
data=json.loads(p.read_bytes())
ans=mod.refine(data,name[6:],p,min(float(os.environ['OR_UNTIL']),time.monotonic()+float(secs))-3)
assert Path('time_envelope.json').is_file() and ans['lower_bound']<=ans['upper_bound']
ans.update(instance_sha256=j['sha'][0],case_key=name)
Path(dst).write_text(json.dumps(ans,allow_nan=False))
print(ans)
