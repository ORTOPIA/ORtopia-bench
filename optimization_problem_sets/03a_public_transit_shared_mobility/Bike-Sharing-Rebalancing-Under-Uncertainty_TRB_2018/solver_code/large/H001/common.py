import sys,os
from pathlib import Path
OUT=Path(__file__).resolve().parent
sys.path.insert(0,str(OUT.parent))
from frozen101 import *
def log(pid,lower,upper,exact,method,note='',evidence=None,**info):
    data=dict(lower=lower,upper=upper,exact=exact,method=method,note=note,evidence=evidence or pid+'.json',**info)
    data.update(input_sha256=jobs[pid]['sha'],array_sha256=jobs[pid]['data'],module_sha256=sha((batch/(jobs[pid]['mod']+'.py')).read_bytes()))
    (OUT/(pid+'.json')).write_text(json.dumps(data,ensure_ascii=False,indent=2,default=lambda x:x.item(),allow_nan=False),encoding='utf8')
    print(pid,lower,upper,exact,note[:160],flush=True)
