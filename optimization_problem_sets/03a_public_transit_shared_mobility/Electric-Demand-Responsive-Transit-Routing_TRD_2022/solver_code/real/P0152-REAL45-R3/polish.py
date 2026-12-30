from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0152-REAL45-R3'
ANSWER=PROJECT/'solutions'/'real'/'P0152-REAL45-R3'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0152'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

from primal import *
@lru_cache(None)
def refine(i,j,k):
 # LP for a fixed route chain and charging disjunction, independent per vehicle
 ids=(i,j,k);base=sum(C[q][-1] for q in ids)
 elapsed=np.array([C[q][3]/60 for q in ids]);e=np.array([C[q][5]/rate for q in ids])
 obj=[0.]*3+[cp]*2+[w*L[q] for ix in ids for q in C[ix][1]]
 res=None
 for h1,h2 in itertools.product(range(2),repeat=2):
  mat=[];rhs=[]
  def le(row,b):
   v=[0.]*14
   for n,m in row.items():v[n]=m
   mat.append(v);rhs.append(b)
  le({0:1},205-elapsed[0])
  for a,h in enumerate([h1,h2]):
   row={a:1,a+1:-1,3+a:1}
   le(row,-elapsed[a])
   if h==0:le({k:-v for k,v in row.items()},elapsed[a])
   le({a+1:1,a:-1},205+elapsed[a]-elapsed[a+1])
   cc={3+l:1 for l in range(a+1)}
   en=sum(e[:a+1])
   le(cc,en-(1-h))
   le({k:-v for k,v in cc.items()},Bmax-en-e[a+1])
   if h==1:le({k:-v for k,v in cc.items()},1-en)
  for a,ix in enumerate(ids):
   for b0,off in enumerate(C[ix][4]):
    le({a:1,5+3*a+b0:-1},off/60)
    le({a:-1,5+3*a+b0:-1},-off/60)
  sol=linprog(obj,A_ub=mat,b_ub=rhs,options={'threads':1})
  if sol.status==2:continue
  assert sol.success
  val=float(sol.fun+price*sum(elapsed)-base)
  if res is None or res[-1]>val:res=(tuple(map(float,sol.x[:3])),tuple(map(float,sol.x[3:5]))+(0.,),(h1,h2,0),val)
 return res
def polish(z):
 seqs=[[q for q in z if C[q][0]==h] for h in range(3)]
 win=None
 for p1 in itertools.permutations(seqs[1]):
  for p2 in itertools.permutations(seqs[2]):
   groups=list(zip(seqs[0],p1,p2));scores=[refine(*g) for g in groups]
   if None in scores:continue
   value=sum(q[-1] for q in scores)+sum(C[j][-1] for j in z)+K*fixed+K*Pmax*trip
   if win is None or value<win[0]:win=(value,groups,scores)
 return win
if __name__=='__main__':
 wins=[]
 for mu in (2,1,0):
  z=json.load(open('master%d.json'%mu))['selected']
  a=polish(z);print('mu',mu,a[0] if a else '-',flush=True)
  if a:wins.append(a)
 if wins:
  a=min(wins);pack(a);save('best.json',a);print(a)
