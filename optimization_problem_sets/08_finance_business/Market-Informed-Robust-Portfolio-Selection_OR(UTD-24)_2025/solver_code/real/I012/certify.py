from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'I012'
ANSWER=PROJECT/'solutions'/'real'/'I012'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0074'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

"""Restore a rigorous full-sample objective interval and a dual lower bound.
Only the 160-byte sample rows and fixed I012 header are required. No historical
lower bound, objective, floating-point feasibility flag or quota is consumed.
"""
from pathlib import Path as P
import gzip
import json,os,sys,hashlib,ctypes as c,time,numpy as np
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from math import isqrt
root=P(__file__).resolve().parent

def read(p):return json.loads(P(p).read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
def save(p,r):
 p=P(p);t=P(str(p)+'.tmp');t.write_text(json.dumps(r,indent=1)+'\n');os.replace(t,p)
def raw(p,expected):
 b=P(p).read_bytes();assert sha(b)==expected;return json.loads(b)
q=dict(input_path=INPUT,decision_path=RESULT,model_path=PROJECT/'mathematical_model.tex',model_sha=rd(INPUT)['model']['sha256'],input_sha=hashlib.sha256(INPUT.read_bytes()).hexdigest(),decision_sha=hashlib.sha256(RESULT.read_bytes()).hexdigest())
assert q['input_sha']=='d0a447bc28f704f57fb3d2a08bab102e679959991932a1a23411e3b2eb44d082'
h=raw(q['input_path'],q['input_sha']);pkt=raw(q['decision_path'],q['decision_sha'])
assert sha(P(q['model_path']).read_bytes())==h['model']['sha256']==q['model_sha']
d=pkt['decisions'];N=h['sample_count'];assert N%2==0
J=N//2;M=len(h['chunks'])
a,b=map(F,d['alpha']);beta,l,mu,w=map(F,[d['beta'],d['lambda1'],d['lambda2'],d['w']])
assert a==b==F(1,2) and w==F(387,395) and l==F(395,8) and beta==F(-4,395)
assert a*a+b*b==(1-w)*l/2 and d['theta']=='soc_hinge' and d['z']=='row_equality'
rho=F(h['parameters']['rho']);B=10**16;R=10**13
const=int((F(4,395)-mu)*B)
import subprocess
subprocess.run(['g++','-std=c++17','-O3','-fPIC','-shared',str(root/'bound.cpp'),'-o','bound.so'],check=True)
lib=c.CDLL(str(P('bound.so').resolve()))
pt=c.c_void_p
lib.bound.argtypes=[pt,c.c_int,c.c_longlong,pt,pt];lib.bound.restype=None
def decoder():
 import zstandard
 return zstandard.ZstdDecompressor()
def locate():
 for folder in (DATA,DATA/'native',DATA/'supplement',P(os.environ.get('ORTOPIA_EMPIRICAL_DIR',DATA))):
  if folder.is_dir():
   for f in sorted(folder.glob('samples_*.bin.*')):
    if f.suffix in ('.gz','.zst'):yield int(f.name[8:14]),f

def one(item):
 j,f=item;ch=h['chunks'][j];k=ch['rows']
 raw=gzip.decompress(f.read_bytes()) if f.suffix==".gz" else decoder().decompress(f.read_bytes(),max_output_size=160*k)
 assert len(raw)==160*k and sha(raw)==ch['samples']['uncompressed_sha256'],j
 buf=c.create_string_buffer(16*19);bits=np.empty(k,dtype='u1')
 lib.bound(raw,k,const,buf,bits.ctypes.data)
 v=[int.from_bytes(buf[x:x+16],'little',signed=True) for x in range(0,len(buf),16)]
 assert v[2]==int(bits.sum())
 return [j,*v,sha(np.packbits(bits,bitorder='little').tobytes())]
def finish(stats):
 assert len(stats)==M and sum(h['chunks'][j]['rows']for j in stats)==N
 lo,hi,count,dist,S,D,S2,D2,amb=[sum(stats[j][k] for j in stats) for k in range(1,10)]
 need=J-count;start=10 if need>0 else 15
 shortlisted=sorted((v[start+1],j,v[start],*v[start+2:start+5])for j,v in stats.items() if v[start]>=0)
 assert len(shortlisted)>=abs(need)
 changes=[];step=1 if need>0 else -1
 for key,j,off,m,s,u in shortlisted[:abs(need)]:
  count+=step;dist+=step*m;S+=step*s;D+=step*u;S2+=step*s*s;D2+=step*u*u
  changes.append([h['chunks'][j]['start_index']+off,step])
 assert count==J
 delta=rho-F(dist,N*10**26);assert delta>0
 scale=10**30
 rt=F(isqrt((delta.numerator*scale**2)//delta.denominator),scale)
 assert rt**2<=delta<(rt+F(1,scale))**2
 # s/R approximates Y1+Y2, u/R approximates Y1-Y2.
 # Absolute errors are bounded by 2/R for each. |Y1|,|Y2| <= 1.
 e=F(1,R);s0=F(S,2*R*J);d0=F(D,R*J)
 mean_hi=s0+e;diff_abs=abs(d0)+2*e
 second_s=F(S2,4*R*R*J);second_d=F(D2,R*R*J)
 variance_lo=max(F(0),second_s-3*e-(abs(s0)+e)**2)
 # 2|Cov| <= Var(Ybar)+Var(Ydiff) <= E(Ybar^2)+E(Ydiff^2).
 twice_cov=second_s+second_d+12*e
 coeff=diff_abs+twice_cov
 lower=rt-mean_hi+variance_lo-coeff**2/(6*rt)
 hinge_lo=rho*l+mu/2+F(lo,N*B);upper=rho*l+mu/2+F(hi,N*B)
 assert 0<lower<=hinge_lo<=upper
 report=dict(pid='P0074',model_sha=q['model_sha'],input_sha=q['input_sha'],decision_sha=q['decision_sha'],all_samples_authenticated=True,registered_blocks=M,rows=N,rows_with_indeterminate_sign=amb,denominator=B,integer_hinge_lower_sum=lo,integer_hinge_upper_sum=hi,
   primal_interval=list(map(str,[hinge_lo,upper])),primal_decimal=[float(hinge_lo),float(upper)],
   dual=dict(rule='lo_i > 0, then changes, global zero-based rows',q_weight='1/N',selected=count,changes=changes,sum_distance_numerator=dist,return_scale=R,S=S,D=D,S2=S2,D2=D2,delta=str(delta),floor_sqrt=str(rt),variance_lower=str(variance_lo),linear_abs=str(coeff)),
   bound_interval=[str(lower),str(upper)],bound_decimal=[float(lower),float(upper)],relative_width_lower_denominator=str((upper-lower)/lower),width_percent=float(100*(upper-lower)/lower),
   code_sha=sha((root/'bound.cpp').read_bytes()),audit_sha=sha(P(__file__).read_bytes()),integer_rows_path=str(P('bound_rows.jsonl').resolve()),integer_rows_sha=sha(P('bound_rows.jsonl').read_bytes()),optimality_proven=False)
 save('integer_certificate.json',report);print('CERTIFIED',report['bound_decimal'],report['width_percent'],flush=True)
if __name__=='__main__':
 done={};t0=time.time();limit=10 if '--preview' in sys.argv else M
 if '--preview'in sys.argv:
  files=dict(locate())
  for j in range(limit):print(one((j,files[j]))[:10])
  raise SystemExit
 filename=P('bound_rows.jsonl')
 if '--summarize'in sys.argv:
  rows={v[0]:v for v in map(json.loads,filename.read_text().splitlines())}
  finish(rows);raise SystemExit
 with ThreadPoolExecutor(max_workers=2) as pool,filename.open('w')as output:
  while len(done)<M:
   assert time.time()-t0<14000
   ready={}
   ready={j:f for j,f in locate() if 0<=j<M and j not in done}
   if not ready:raise FileNotFoundError('Missing sample blocks. Supply the original gzip or zstd samples via ORTOPIA_EMPIRICAL_DIR')
   for jset in range(0,len(ready),512):
    block=list(ready.items())[jset:jset+512]
    for v in pool.map(one,block):
     j=v[0];done[j]=v;output.write(json.dumps(v,separators=(',',':'))+'\n')
    output.flush()
    save('integer_progress.json',dict(blocks=len(done),samples=sum(h['chunks'][j]['rows']for j in done),elapsed=time.time()-t0))
    print('integer',len(done),round(time.time()-t0,1),flush=True)
 finish(done)
