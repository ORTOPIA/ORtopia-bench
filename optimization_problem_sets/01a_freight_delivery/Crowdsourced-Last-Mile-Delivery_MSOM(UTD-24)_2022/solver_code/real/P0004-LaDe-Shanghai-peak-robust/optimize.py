from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0004-LaDe-Shanghai-peak-robust'
ANSWER=PROJECT/'solutions'/'real'/'P0004-LaDe-Shanghai-peak-robust'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0004'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

def rootlo(t):
 return F(math.isqrt(t.numerator*10**40//t.denominator),10**20)

def roothi(t):
 return rootlo(t)+F(1,10**20)

def moments(e):
 n,u,q=e
 return F(u,n),F(n*q-u*u,n*n)

def solve(v,unc,sign):
 # sign=+1 uses larger service and travel terms to form a sufficient feasible
 # set for all offsets. sign=-1 builds a necessary relaxation.
 q=v['q'];N=v['N'];M=v['m'];T=v['target_seconds']
 eps=F(*v['epsilon']);ga,gs,gk=[F(*v['gamma_'+e])for e in 'ask']
 A=[moments(v['arrival'][str(u)])for u,w in v['position']]
 S=[moments(v['service'][w])for u,w in v['position']]
 sq=roothi if sign==1 else rootlo
 travel=[F(v['beta_m'],speed)*sq(F(q+1)) for speed in v['speed_mps']]
 def workload(jobs):
  times=[S[i]for j in jobs for i in range(j*q,(j+1)*q)]
  variance=sum(max(F(0),sq(s2)+sign*unc/2)**2 for u,s2 in times)
  basic=sum(u if sign>0 else max(0,u-unc)for u,s2 in times)+sum(travel[j]for j in jobs)
  return basic,gs*sq(variance)
 basic=workload(range(M))[0]
 C=(basic+sum(workload(t)[1]for t in v['J']))/(M*q)
 R=basic/(N*sum(u for u,t in A))
 K=(sum(sorted(v['opportunity_fen_hour'])[:N])+gk*sq(F(N))*v['sigma_fen_hour'])/N
 lo=[(F(0),'zero')];hi=[(F(1),'one'),((1-eps)/R,'capacity')];records=[]
 def add(label,positions,batches,offset):
  w=sum(workload(batches));g=offset*sum(A[i][0]for i in positions)+ga*sq(sum(A[i][1]for i in positions))
  b=T-w
  if b>0:lo.append((g/b,label))
  elif b<0:hi.append((g/b,label))
  else:assert g<=0
  records.append((g,w,label))
 for j in range(M):
  add(f'G{j+1}',range(j*q+1,(j+1)*q),[j],1)
  for t in range(1,j//N+1):
   add(f'F{j+1}_{t}',range((j-t*N)*q,j*q+1),[j-r*N for r in range(t+1)],-1)
 left,lname=max(lo);right,hname=min(hi)
 assert len(records)==420 and left<right and right>0
 assert all(g/right+w<=T for g,w,k in records)
 return dict(C=C,R=R,K=K,lower=left,upper=right,limiting_constraint=hname,activation=lname,checks=len(records))

def enclose(v,unc=F(0)):
 sup=solve(v,unc,+1);relax=solve(v,unc,-1)
 p=sup['upper'];u=relax['upper']
 assert p<=u
 a=relax['K']*relax['C']/(3600*sup['R'])+(1-u)*v['third_party_fen']
 b=sup['K']*sup['C']/(3600*relax['R'])+(1-p)*v['third_party_fen']
 assert 0<a<=b
 return dict(P_low=float(p),P_high=float(u),objective_lower=str(a),objective_upper=str(b),objective_gap=float((b-a)/a),sufficient=sup,necessary=relax)


v=rd(INPUT)
p=enclose(v)
share=F(math.floor(p['sufficient']['upper']*10**13)-1,10**13)
wage=F(math.ceil(p['sufficient']['K']/(share*p['necessary']['R'])*10**10)+1,10**10)
print(json.dumps(dict(decisions=dict(P=float(share),busy_fen_hour=float(wage)),lower=p['objective_lower'],upper=p['objective_upper'])))
