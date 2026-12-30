"""Registered I012, full SOCP recourse via a bijective nonnegative-slack codec."""
from pathlib import Path
from fractions import Fraction as F
from decimal import Decimal,localcontext
import hashlib,json,math,os,gzip
import numpy as np
HEADER='d0a447bc28f704f57fb3d2a08bab102e679959991932a1a23411e3b2eb44d082'
def require(c,msg):
 if not c:raise ValueError(msg)
def rational(x):
 require(type(x)in (str,int,Decimal,F),'finite decimal/rational')
 return F(x)
def sha(x):return hashlib.sha256(x).hexdigest()
def data_dirs(ip):
 env=os.environ.get('ORTOPIA_EMPIRICAL_DIR')
 roots=([Path(env)] if env else [])+[Path(ip).parent,Path(__file__).resolve().parent]
 return [p for r in roots for p in (r,r/'native',r/'supplement') if p.is_dir()]
def rows(ch,dirs):
 a=ch['samples'];name=a['path']
 require(name=='samples_%06d.bin.gz'%ch['chunk'],'registered sample path')
 for root in dirs:
  f=root/(name[:-2]+'zst')
  if f.is_file():
   import zstandard
   raw=zstandard.ZstdDecompressor().decompress(f.read_bytes(),max_output_size=a['uncompressed_bytes'])
   break
  f=root/name
  if f.is_file():
   payload=f.read_bytes()
   if sha(payload)!=a['sha256']:raise FileNotFoundError('unrecognized gzip '+name)
   raw=gzip.decompress(payload);break
 else:raise FileNotFoundError('missing registered sample '+name)
 if len(raw)!=a['uncompressed_bytes'] or sha(raw)!=a['uncompressed_sha256']:raise FileNotFoundError('uncompressed sample mismatch '+name)
 return np.frombuffer(raw,dtype='<i8').reshape(ch['rows'],20)
def parse(d,N):
 require(set(d)=={'alpha','beta','lambda1','lambda2','w','theta','z'},'full decision set required')
 require(d['z']=='row_equality','z is determined by its row equality')
 a,b=map(rational,d['alpha'])
 beta,l,mu,w=[rational(d[k]) for k in ('beta','lambda1','lambda2','w')]
 require(min(a,b,l,w,1-w)>=0 and a+b==1 and 2*(a*a+b*b)<=(1-w)*l,'simplex, sign or first cone')
 t=d['theta'];extra=F(0)
 if t!='soc_hinge':
  require(type(t)is dict and set(t)<={'base','plus','all_plus'} and t.get('base')=='soc_hinge','use theta = soc_hinge + arbitrary nonnegative per-row excesses')
  base=rational(t.get('all_plus',0))
  require(base>=0,'negative uniform surplus')
  seen=set();extra=N*base
  for index,value in t.get('plus',[]):
   require(type(index)is int and 0<=index<N and index not in seen,'duplicate or invalid sample index')
   seen.add(index);v=rational(value);require(base+v>=0,'row theta below cone/domain minimum')
   extra+=v
 return (a,b,beta,l,mu,w),extra
def dec(x):
 with localcontext() as ctx:
  ctx.prec=65
  return Decimal(x.numerator)/Decimal(x.denominator)
def as_ld(x):return np.longdouble(str(dec(x)))
def reject_zero(first):
 # A zero-w assignment would make y_i'alpha constant for every i.
 # Find two independent observed differences, forcing alpha=0.
 def val(row):return F(int(row[16]),int(row[17])),F(int(row[18]),int(row[19]))
 u,v=val(first[0]);base=None
 for row in first[1:]:
  p,q=val(row);p-=u;q-=v
  if not (p or q):continue
  if base is None:base=p,q
  elif base[0]*q!=base[1]*p:raise ValueError('zero-w implies zero portfolio by two independent observed return differences')
 raise FileNotFoundError('zero-w rank witness not found')
def score(h,files,scalars,excess):
 a,b,beta,l,mu,w=scalars;N=h['sample_count'];rho=F(h['parameters']['rho'])
 if not w:reject_zero(rows(h['chunks'][0],files))
 # The expression names exact rational row variables. Floating point is
 # used only to report a score. The published point also has a separate
 # integer enclosure from bound.cpp and certify.py.
 ft=h['feature_transform'];q=h['query'];scale=np.longdouble(ft['common_denominator'])
 require(int(scale)==q['x0_common_denominator'] and h['parameters']['epsilon']=='1/2' and h['parameters']['eta']=='1','header schema')
 aa,bb,shift,lam,c,ww=[as_ld(v)for v in (a,b,beta+F(1,2),l,mu/2+F(1,4)+beta,w)]
 totals=[];count=0
 for ch in h['chunks']:
  r=rows(ch,files)
  require(ch['start_index']==count and int(r[0,0])==ch['first_ETH_trade_ID'] and int(r[-1,0])==ch['last_ETH_trade_ID'],'training order')
  count+=len(r);z=np.zeros(len(r),dtype=np.longdouble)
  for idx,m,x0 in zip(ft['raw_columns'],ft['integer_multipliers'],q['x0_coordinate_numerators']):
   z+=((np.longdouble(m)*r[:,idx].astype(np.longdouble)-np.longdouble(x0))/scale)**2
  y=aa*r[:,16].astype(np.longdouble)/r[:,17]+bb*r[:,18].astype(np.longdouble)/r[:,19]
  v=2*((y-shift)**2/ww-c)-lam*z
  totals.append(np.maximum(0,v).sum(dtype=np.longdouble))
 require(count==N,'sample count')
 return float(np.sum(totals,dtype=np.longdouble)/N+as_ld(rho*l+mu/2+excess/N))
def check(pid,instance,solution,scratch):
 try:
  ip=Path(instance);s=Path(solution);hdr=ip.read_bytes()
  require(sha(hdr)==HEADER and pid=='P0074','wrong instance')
  h=json.loads(hdr);pkt=json.loads(s.read_bytes(),parse_float=Decimal)
  require(pkt.get('instance_sha256',HEADER)==HEADER and pkt.get('problem_id',pid)==pid and pkt.get('instance_id','I012')=='I012','packet binding')
  ss,e=parse(pkt['decisions'],h['sample_count'])
  value=score(h,data_dirs(ip),ss,e)
  if not math.isfinite(value):raise ArithmeticError('non-finite report, use higher precision')
  return dict(passed=True,category='verified',value=value,verified_objective=value,objective_verified=True,individual_rows_read=True,registered_rows=h['sample_count'],samples_authenticated=len(h['chunks']),excess_sum=str(e),optimality_checked=False)
 except (FileNotFoundError,OSError,ImportError,ArithmeticError) as e:return dict(passed=None,category='incomplete',reason=str(e)[:280])
 except (ValueError,TypeError,KeyError,IndexError,AttributeError) as e:return dict(passed=False,category='invalid_candidate',reason=str(e)[:280])
