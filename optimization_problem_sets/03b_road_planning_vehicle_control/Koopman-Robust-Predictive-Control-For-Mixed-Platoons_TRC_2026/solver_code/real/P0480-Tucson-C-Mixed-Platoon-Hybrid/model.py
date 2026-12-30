from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0480-Tucson-C-Mixed-Platoon-Hybrid'
ANSWER=PROJECT/'solutions'/'real'/'P0480-Tucson-C-Mixed-Platoon-Hybrid'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'optimal_solution.json'
PID='P0480'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)
from pathlib import Path

from fractions import Fraction as F

from itertools import product

from collections import defaultdict

from copy import deepcopy

import hashlib,math,json,os,sys

sys.dont_write_bytecode=True

ROOT=Path(__file__).resolve().parent



def rd(p):return json.loads(Path(p).read_bytes())

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def digest(obj):return hashlib.sha256(json.dumps(obj,ensure_ascii=False,separators=(',',':'),sort_keys=True,default=str,allow_nan=False).encode()).hexdigest()

def q(v):
 if type(v)not in (int,str,float,F):raise TypeError('invalid scalar')
 return F(str(v))if type(v)!=F else v

def require(ok,reason):
 if not ok:raise ValueError(reason)

def reject(fn,part):
 try:fn()
 except (ValueError,AssertionError,TypeError,KeyError,ArithmeticError,IndexError)as err:
  if part not in str(err):raise
  return str(err)
 raise AssertionError('invalid candidate accepted: '+part)



def dot(a,b):
 assert len(a)==len(b)
 return sum(v*w for v,w in zip(a,b))

def unit(n,i):return [int(k==i)for k in range(n)]

def mv(A,x):return [dot(row,x)for row in A]

def colscale(A):
 S=[math.lcm(*(q(v).denominator for v in a))for a in zip(*A)]
 AA=[[int(x*d)for x,d in zip(row,S)]for row in A]
 assert all(F(z,d)==v for orig,row in zip(A,AA)for z,d,v in zip(row,S,orig))
 return AA,S

def inverse(M):
 n=len(M)
 z=[list(map(q,a))+unit(n,i)for i,a in enumerate(M)]
 for i in range(n):
  t=z[i][i];require(t>0,'rank premise')
  z[i]=[v/t for v in z[i]]
  for j in range(n):
   if i==j:continue
   s=z[j][i];z[j]=[v-s*w for v,w in zip(z[j],z[i])]
 assert all(row[:n]==unit(n,i)for i,row in enumerate(z))
 return [row[n:]for row in z]

def gram(A):
 t=list(zip(*A));return [[dot(a,b)for b in t]for a in t]

def lift(x,encoder):
 k,b=map(q,encoder)
 a=list(map(q,x));require(len(a)==4,'physical dimension')
 return a+[F(1),max(F(),a[3]-k*a[2]-b)]

class Data480:
 def __init__(self,x):
  self.x=x
  Y=[list(map(q,r))for r in x['offline']]
  M=[lift(r[:4],x['encoder'])+r[4:]for r in Y]
  self.n=len(M)-1;assert len(M)==4381 and all(len(row)==9 for row in M)
  self.sigma=list(map(q,x['sigma']))
  assert [i for i,k in enumerate(self.sigma)if k]==[3,5] and min(self.sigma)>=0 and list(map(q,x['projection_error']))==[0]*4
  A,s=colscale(M[:-1]);B,t=colscale([row[:6]for row in M[1:]])
  # Columns of A are scaled by s. The exact pseudoinverse of the transposed design is A (A^T A)^(-1) diag(s).
  G=inverse(gram(A));inverse(gram(B))
  H=[[v*s[i]for i,v in enumerate(row)]for row in G]
  P=math.lcm(*(v.denominator for row in H for v in row))
  W=[[int(v*P)for v in row]for row in zip(*H)]
  self.P=P;self.W=[mv(W,row)for row in A]
  self.K=[[F(dot(a,b),P*t[j])for b in zip(*self.W)]for j,a in enumerate(zip(*B))]
  for j,a in enumerate(zip(*A)):
   assert [F(dot(a,b),P*s[j])for b in zip(*self.W)]==unit(9,j)
  self.mx=[]
  for j,row in enumerate(self.K):
   h=[v/s[i]for i,v in enumerate(row)]
   d=math.lcm(t[j],*(v.denominator for v in h))
   g=[int(v*d)for v in h]
   err=max(abs(dot(a,g)-b[j]*(d//t[j]))for a,b in zip(A,B))
   self.mx.append(F(err,d))
  self.E,self.T,self.U=map(q,[x['limits'][k]for k in ('head','actuation','control')])
  self.e=q(x['epsilon']);self.target=list(map(q,x['target']));self.N=x['N']
  self.b=[q(x['limits'][k]) for k in ('space','velocity')]*2
  w=x['weights'];a,b,self.R,f=[q(w[k])for k in ('gap','speed','control','decay')]
  self.Q=[a,b,f*a,f*b];assert 0<f<=1 and min(self.Q)>0 and self.R>0
  require(abs(self.e)<=self.E and self.N==6,'disturbance and horizon')
  self.z=lift(x['X0'],x['encoder'])
  self.cache={}
 def norm(self,h):
  key=tuple(h)
  if key not in self.cache:
   d=math.lcm(*(v.denominator for v in h));a,b,c,e,f,g,i,j,k=[int(v*d)for v in h]
   s=sum(abs(A*a+B*b+C*c+D*e+E*f+F0*g+G*i+H*j+I*k)for A,B,C,D,E,F0,G,H,I in self.W)
   self.cache[key]=F(s,d*self.P)
  return self.cache[key]



def initial(L):
 require(L.x['initial']=='singleton_lift','initialization tag')
 return dict(x0=L.x['X0'],encoder=L.x['encoder'],physical_generators=[],lifted=L.z,lifted_generators=[],rule='Image of the measured singleton under (19),(26),(27). Appendix B starts exact and overapproximated lifts at the same initial set. No matrix pseudoinverse is used to initialize.')

def basis(L):
 assert L.K[0]==[1,F(-1,30),0,0,0,0,0,F(1,30),0]
 assert L.K[1]==[0,1,0,0,0,0,F(1,30),0,F(1,30)]
 assert L.K[2]==[0,F(1,30),1,F(-1,30),0,0,0,0,0]
 assert L.K[4]==unit(9,4)
 assert all(v<=h for v,h in zip(L.mx,L.sigma))
 Y=[list(map(q,r))for r in L.x['offline']]
 assert all(len(y)==7 and abs(y[4])<=L.U and abs(y[5])<=L.E and abs(y[6])<=L.T for y in Y)
 return dict(transitions=L.n,design_rank=9,lifted_next_rank=6,physical_reader='[I4 0] exactly',residual_max=L.mx,registered_sigma=L.sigma,coefficient_digest=digest(L.K))

def reduced(L):
 # Contributions that hold for every control even after dropping physical-domain containment.
 n=L.N;H=[[L.R*int(i==j)for i in range(n)]for j in range(n)];B=[F()]*n
 s,v,h,w=L.z[:4];r,t,z,_=L.target
 constant=L.Q[2]*(h+(v-w)/30-z)**2
 def add(base,row,weight):
  nonlocal constant
  assert base-L.U*sum(map(abs,row))>0
  constant+=weight*base*base
  for i in range(n):
   B[i]+=weight*base*row[i]
   for j in range(n):H[i][j]+=weight*row[i]*row[j]
 for j in range(1,n+1):
  if j<=4:
   add(s-r+j*(L.e-L.E-v)/30-j*(j-1)*L.T/1800,[F(-max(0,j-i-1),900)for i in range(n)],L.Q[0])
  add(v-t-j*L.T/30,[F(int(i<j),30)for i in range(n)],L.Q[1])
 inv=inverse([row[1:] for row in H[1:]])
 rest=H[0][1:]
 y=mv(inv,B[1:]);z=mv(inv,rest)
 A=H[0][0]-dot(rest,z);b=B[0]-dot(rest,y);c=constant-dot(B[1:],y)
 assert A>0
 return A,b,c,y,z

def lower480(L):
 A,b,c,y,z=reduced(L)
 ubar=L.U;sig=L.sigma[3];best=None;cases=[]
 for H,F0 in product((-1,1),repeat=2):
  corner=L.z+[F(),L.e+H*L.E,F0*L.T]
  base=dot(L.K[3],corner)-sig-L.target[3]
  slope=L.K[3][6];w=L.Q[3]
  # Exact breakpoints of every absolute value in ||P*[z0;u;head;attack]||_1.
  den=math.lcm(*(a.denominator for a in corner))
  xvec=[int(v*den)for v in corner]
  cuts=defaultdict(lambda:[0,0]);f0=f1=0
  for row in L.W:
   a=dot(row,xvec);r=row[6]*den
   pos=a-ubar*r
   sign=1 if pos>0 or (pos==0 and r>=0) else -1
   f0+=sign*a;f1+=sign*r
   if r and -ubar<F(-a,r)<ubar:
    split=cuts[F(-a,r)]
    split[0]-=2*sign*a;split[1]-=2*sign*r
  scale=L.P*den
  left=-ubar;record=None
  for right in sorted([*cuts,ubar]):
   e=base-sig*F(f0,scale);r=slope-sig*F(f1,scale)
   assert min(e+r*left,e+r*right)>0
   alpha=A+w*r*r;beta=b+w*r*e;gamma=c+w*e*e
   u=max(left,min(right,-beta/alpha))
   val=alpha*u*u+2*beta*u+gamma
   if record is None or val<record[0]:record=(val,u,left,right)
   left=right
   if right in cuts:
    f0+=cuts[right][0];f1+=cuts[right][1]
  assert left==ubar
  val,u,l,r=record
  if best is None or val<best[0]:best=(val,u,H,F0)
  cases.append(dict(head=H,attack=F0,intervals=len(cuts)+1,minimum=float(val),argmin=float(u),bracket=[float(l),float(r)]))
 value,first,_,_=best
 action=[first]+[-r-s*first for r,s in zip(y,z)]
 assert max(map(abs,action))<=ubar
 return value,action,cases

def witnesses(L,u):
 # Any direct uncertain one-step product is allowed. Independent generator coefficients
 # for rows 3 and 5 permit these extreme trajectories, including fresh additive sigma.
 out=[]
 for h,a,i,j in product((-1,1),repeat=4):
  z=L.z;seq=[]
  for p in u:
   v=z+[p,L.e+h*L.E,a*L.T]
   radius=1+L.norm(v);z=mv(L.K,v)
   z[3]+=i*L.sigma[3]*radius;z[5]+=j*L.sigma[5]*radius
   seq.append(z[:4])
  out.append(seq)
 return [[(min(t[k][j] for t in out),max(t[k][j]for t in out))for j in range(4)]for k in range(L.N)]

def enclosure(L,u):
 # Triangle inequality gives a sufficient outer certificate without shrinking the original interval.
 c=L.z;dirs=[];bounds=[]
 for p in u:
  d=[v+[0,0,0]for v in dirs]
  rad=1+max(L.norm(c+[p,L.e+h*L.E,a*L.T])for h,a in product((-1,1),repeat=2))+sum(L.norm(v)for v in d)
  c=mv(L.K,c+[p,L.e,0])
  dirs=[mv(L.K,v)for v in d+[([0]*7+[L.E,0]),([0]*8+[L.T])]]
  dirs.extend([[s*int(i==j)*rad for i in range(6)]for j,s in enumerate(L.sigma)if s])
  span=[sum(abs(v[j])for v in dirs)for j in range(4)]
  margin=[L.b[j]-abs(c[j]-L.target[j])-span[j]for j in range(4)]
  require(min(margin)>=0,'outer containment uncertified')
  bounds.append(list(map(float,margin)))
 return bounds

def validate(L,p,iv,compute=False):
 require(p['initial']==initial(L)or digest(p['initial'])==digest(initial(L)),'inconsistent lifted singleton')
 d=p['decisions'];u=list(map(q,d['u']));X=[list(map(q,r))for r in d['x']]
 require(len(u)==L.N and len(X)==L.N and all(len(r)==4 for r in X),'shape')
 require(max(map(abs,u))<=L.U,'action domain')
 for row in X:require(all(abs(v-r)<=w for v,r,w in zip(row,L.target,L.b)),'physical box')
 if compute:iv=witnesses(L,u)
 for j,row in enumerate(X):
  for v,(l,h) in zip(row,iv[j]):require(l<=v<=h,'inner bracket uncertified')
 return L.R*dot(u,u)+sum((v-r)**2*w for row in X for v,r,w in zip(row,L.target,L.Q))


def replay(x,d):
 L=Data480(x);basis(L)
 assert d['input_sha256']==sha(INPUT)
 value=validate(L,d,None,True)
 opt,_,_=lower480(L)
 assert value>=opt
 return dict(value=str(value),optimal=value==opt)
