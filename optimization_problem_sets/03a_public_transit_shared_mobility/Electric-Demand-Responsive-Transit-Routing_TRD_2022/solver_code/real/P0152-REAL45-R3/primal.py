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

from master import *
from functools import lru_cache
def info(i):
 h,p,d,rr,offset,e,obj=C[i]
 return d/60,rr/60,e/rate
Bmax=usable/rate
@lru_cache(None)
def fast(A,B,D):
 a,r1,e1=info(A);b,r2,e2=info(B);c,r3,e3=info(D)
 g1=b-a-r1;g2=c-b-r2
 if min(g1,g2)<-1e-7 or max(r1+a,b+r2-a-r1,c+r3-b-r2)>T/60+1e-7:return None
 c1=min(g1,e1);c2=min(g2,e1+e2-c1)
 h1=int(g1>=e1-1-1e-8);h2=int(g2>=e1+e2-c1-1-1e-8)
 if c1<e1+e2-Bmax-1e-6 or c1+c2<e1+e2+e3-Bmax-1e-6:return None
 if h2:c2=max(0,e1+e2-c1-1)
 elif h1:c1=max(e1-1,e1+e2-Bmax,e1+e2+e3-Bmax-c2)
 return ((a,b,c),(c1,c2,0),(h1,h2,0),cp*(c1+c2))
def pair(z):
 seqs=[[q for q in z if C[q][0]==h] for h in range(3)]
 win=None
 for p1 in itertools.permutations(seqs[1]):
  for p2 in itertools.permutations(seqs[2]):
   groups=list(zip(seqs[0],p1,p2));scores=[fast(*g) for g in groups]
   if None in scores:continue
   value=sum(q[-1] for q in scores)+sum(C[j][-1] for j in z)+K*fixed+K*Pmax*trip
   if win is None or value<win[0]:win=(value,groups,scores)
 return win
def pack(win):
 value,groups,scores=win
 vehicles=[];mu={}
 for k,(g,stats) in enumerate(zip(groups,scores)):
  times,ch,hs,_=stats
  trips=[];soc=1
  for h,i in enumerate(g):
   _,p,_,duration,offset,e,_=C[i];depart=times[h];clock=depart+duration/60
   for pos,u in enumerate(p):mu[str(u)]=pos+1
   _,_,loads,_=pattern(p)
   arr=soc-e/bat
   trips.append(dict(route=[0,*p,0],departure=depart,pickup=[depart+(b[u]-f)/60 for u,f in zip(p,offset)],load=loads,depot_arrival=clock,travel=duration/60,energy_kWh=e,departure_soc=soc,arrival_soc=arr,charge_min=ch[h],wait_after_min=max(0,times[h+1]-clock-ch[h]) if h<2 else 0,h=hs[h]))
   soc=arr+rate*ch[h]/bat
  vehicles.append(dict(vehicle=k,initial_wait_min=times[0],trips=trips,terminal_soc=soc))
 ans=dict(problem_id='P0152',instance_sha256=sha(INPUT),decisions=dict(vehicles=vehicles,mu=mu))
 save('solution.json',ans)
 a=runpy.run_path(str(PROJECT/'feasibility_checker/empirical.py'))['check']('P0152',INPUT,P('solution.json'),P('.'))
 assert a['passed'] and abs(a['value']-value)<1e-5,(a,value)
 print('UB',value)
 return a
if __name__=='__main__':
 wins=[]
 for mu in (0,1,2):
  z=json.load(open('master%d.json'%mu))['selected']
  try:
   result=pair(z);print('mu',mu,result)
   if result:wins.append(result)
  except Exception as e:print(e)
 if wins:pack(min(wins))
