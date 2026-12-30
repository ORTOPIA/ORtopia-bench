from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0161-REAL45-R3'
ANSWER=PROJECT/'solutions'/'real'/'P0161-REAL45-R3'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0161'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import time, tempfile, importlib.util, random, traceback, subprocess
from collections import Counter,defaultdict
R=P.cwd()
p=PID
(R/p).mkdir(exist_ok=True)
os.environ['ORTOPIA_EMPIRICAL_DIR']=str(DATA)
sys.path.insert(0,str(PROJECT/'feasibility_checker'))
spec=importlib.util.spec_from_file_location('empirical',PROJECT/'feasibility_checker/empirical.py')
ch=importlib.util.module_from_spec(spec);sys.modules[spec.name]=ch;spec.loader.exec_module(ch)
x=rd(INPUT);c=rd(RESULT)['decisions']
def put(f,d):P(f).write_text(json.dumps(d,default=lambda x:x.item()if hasattr(x,'item')else str(x),allow_nan=False)+'\n')
def test(p,ch,cand,tag):
 out=rd(RESULT);out.pop('benchmark',None);out['decisions']=cand
 f=R/p/(tag+'.json');put(f,out)
 with tempfile.TemporaryDirectory(dir=R/p)as tmp:res=ch.check(p,INPUT,f,P(tmp))
 put(R/p/(tag+'-replay.json'),res)
 return res
def seed(n):return int(os.environ.get('SEARCH_SEED',n))

import numpy as np,numba as nb,random
p='P0161';d=x['completed_model_data'];q=R/p
T=7200; l=d['passengers'];D=np.zeros((3,3),np.int32);E=np.zeros_like(D,dtype=float);cost=np.zeros_like(D)
for a in range(3):
 for b in range(3):
  if a!=b:
   k=f'{a}_{b}';D[a,b]=round(10*d['flight_minutes'][k]);E[a,b]=d['energy'][k];cost[a,b]=round(100*d['cost'][k])
fare=np.array([round(100*(z['p_a']+(z['fs']if z['so_a']else z['fd']))) for z in l])
def net(seq):return sum(int(fare[i])for i in set(i for e in seq for i in e['groups']))-sum(cost[e['origin'],e['destination']]for e in seq)
@nb.njit
def dp(B,F,C,D,base,grid,dt,A,en,charge,reserve,remain):
 # forward relax ready states. Idle at the base until first departure.
 bad=-99999999
 val=np.full((7201,3,A+1),bad,np.int32)
 prev=np.full((7201,3,A+1),-1,np.int32)
 out=bad;final=-1
 for s in range(150,7201):
  for a in range(3):
   if a==base and s<=remain and s%dt==0:val[s,a,A]=0
   if s%dt!=0:continue
   best=bad
   for u in range(A,reserve-1,-1):
    now=val[s,a,u]
    if now<=best:continue
    best=now
    origin=(3*s+a)*(A+1)+u
    if s+dt<=7200 and B[s+dt,a]==B[s,a]:
     u2=min(A,u+(1 if a!=1 else 0))
     if now>val[s+dt,a,u2]:
      val[s+dt,a,u2]=now;prev[s+dt,a,u2]=origin
    for b in range(3):
     if b==a:continue
     t=s+D[a,b];e=u-en[a,b]
     if t>7200 or e<reserve or C[s,a,b]:continue
     v=now+F[s,a,b]
     if b==base and v>out and B[7201,b]==B[t,b]:
      out=v;final=origin
     r=(t+149+dt)//dt*dt
     if r<=7200 and B[r,b]==B[t,b]:
      m=min(A,e+(charge if b!=1 else 0))
      if v>val[r,b,m]:
       val[r,b,m]=v;prev[r,b,m]=origin
 path=[]
 if final>=0:
  end=base
  while final>=0:
   a=(final//(A+1))%3; s=final//(3*(A+1));u=final%(A+1)
   if a!=end:path.append((a,end,s))
   end=a;final=prev[s,a,u]
 return out,path
def improve(air,k,dt,randomness):
 base=d['base'][k];P0=np.zeros((7201,3),np.int32);cor=np.zeros((7201,3,3),np.int32);used=set()
 for kk,seq in enumerate(air):
  if kk==k:continue
  a=d['base'][kk];last=0
  for e in seq:
   b=e['destination'];s=e['departure_tick'];t=e['arrival_tick'];P0[last:s,a]+=1;cor[s:t,a,b]+=1;used.update(e['groups'])
   last=t;a=b
  P0[last:,a]+=1
 B=np.r_[np.zeros((1,3),np.int32),np.cumsum(P0>=np.array([2,2,3]),axis=0)].astype(np.int32)
 remain=np.where(B[:,base]>0)[0];remain=remain[0]-1 if len(remain) else T
 cc=np.r_[np.zeros((1,3,3),np.int32),cor.cumsum(0)]
 C=np.zeros_like(cor);F0=np.zeros_like(cor);g=np.full((7201,3,3,2),-1,dtype=np.int32)
 for a in range(3):
  for b in range(3):
   if a==b:continue
   dur=D[a,b];C[:7201-dur,a,b]=(cc[dur:7201,a,b]-cc[:7201-dur,a,b])>0
   F0[:,a,b]=-cost[a,b]
 for i,z in enumerate(l):
  if i in used or z['q_a']>4:continue
  a,b=z['op_a'],z['dp_a'];r=round(10*z['dt_a']);end=min(r+150,round(10*z['latest_dep']))
  for j in [-1]+[jj for jj,w in enumerate(l[:i])if jj not in used and w['op_a']==a and w['dp_a']==b and w['q_a']+z['q_a']<=4 and abs(w['dt_a']-z['dt_a'])<=15.0001]:
   lo=r;hi=end;v=fare[i]
   if j>=0:
    h=l[j];s=round(h['dt_a']*10);lo=max(lo,s);hi=min(hi,s+150,round(h['latest_dep']*10));v+=fare[j]
   if lo>hi:continue
   if randomness:v+=round(random.uniform(-randomness,randomness))
   v-=cost[a,b];index=slice(lo,hi+1)
   sel=F0[index,a,b]<v
   F0[index,a,b][sel]=v;g[index,a,b][sel]=[i,j]
 grid=10/dt
 out,path=dp(B,F0,C,D,base,grid,dt,round(100*grid),np.ceil(E*grid).astype(np.int32),int(150*.10353936858658639*grid),math.ceil(10.794267825786736*grid),remain)
 seq=[];t=0;state=100
 for a,b,s in path[::-1]:
  groups=[int(i)for i in g[s,a,b] if i>=0]
  charge=min(100-state,d['charge_per_minute']*(s-t)*.1)if seq and a!=1 else 0
  state+=charge-E[a,b];t=int(s+D[a,b])
  seq.append(dict(groups=groups,origin=a,destination=b,departure_tick=s,arrival_tick=t,charge=charge,battery_after=state))
 return seq
def export(air,tag):
 serv=[{'accepted':False,'transfer':False} for _ in l]
 for k,seq in enumerate(air):
  for j,z in enumerate(seq):
   for i in z['groups']:
    if serv[i]['accepted']:serv[i]['transfer']=True
    else:serv[i]={'accepted':True,'transfer':False,'aircraft_and_first_position':[k,j+1]}
 ans=dict(group_service=serv,aircraft=air)
 t=test(p,ch,ans,tag)
 assert t['passed'],t
 return t['value']
random.seed(seed(5853064))
bestair=c['aircraft'];best=float(rd(RESULT)['benchmark']['value'])
for epoch in range(45):
 air=bestair.copy()
 if epoch%4==2:air=[[],[],[],[]]
 for it in range(6):
  order=random.sample(range(4),4)
  for k in order:
   noise=0 if not epoch or it>2 else 8064
   seq=improve(air,k,2 if it==5 else 5,noise)
   if seq and (noise or not air[k] or net(seq)>net(air[k])):air[k]=seq
   if all(air)and sum(net(v) for v in air)/100-sum(z['p_a'] for z in l)>best+1e-6:
    val=export(air,'checkflight')
    assert val>best;best=val;bestair=air.copy()
    export(air,'bestdp')
    print(epoch,it,k,round(best,3),[len(v)for v in air],flush=True)
print('fine',export(bestair,'dpverify'))
