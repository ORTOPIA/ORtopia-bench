from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'lockernyc_mobile_pickups'
ANSWER=PROJECT/'solutions'/'real'/'lockernyc_mobile_pickups'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0494'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

BASE=DATA
def pin(pid):
 need(pid==PID,'identifier')
 return dict(input_path=str(INPUT),input_sha=sha(INPUT),decision_path=str(RESULT))


import gzip,math

from datetime import datetime

pid='P0494'

route_id='RouteID_001948e9-4675-486d-9ec5-912fd8e0770f'

def subset(p):
 # Top-level Amazon objects are keyed by route ID. Stream the matching record only.
 with (gzip.open(p,'rt')if p.suffix=='.gz'else p.open())as f:
  text=''
  while True:
   s=f.read(2**20);need(s,'route missing')
   text+=s;key=json.dumps(route_id)
   if key not in text:text=text[-120:];continue
   index=text.index(':',text.index(key)+len(key))+1
   try:return json.JSONDecoder(parse_constant=lambda _:None).raw_decode(text[index:].lstrip())[0]
   except json.JSONDecodeError:continue

def check(d,x):
 need(set(x)=={'routes'},'decision schema')
 need(d==rd(INPUT),'fields inconsistent with the joint records')
 sites=d['tasks'];N=len(sites);cust=d['customers']
 need(N>=84 and len(cust)>=158 and len({c['package']for c in cust})==len(cust),'sample size and unique package')
 center=[F(a['center'][0])for a in sites]
 need(all(v-u>2 for u,v in zip(center,center[1:])),'packing lower bound')
 for r,y in zip(sites,center):
  block=[c for c in cust if c['station']==r['id']]
  need(len(block)==r['parcels'] and all(c['point']==r['center'] and c['window']==r['window'] and c['radius']==1 for c in block),'unique nearest assignment')
  need(sum(F(q['point'][0])for q in block)==len(block)*y,'center mean')
  need(F(r['window'][1])-F(r['window'][0])==F(r['service']),'one task per site')
 # Any pair of representatives is >2 units apart. Thus P>=N; observed clusters
 # attain P=N with zero squared error and each assigned centre uniquely nearest.
 R=x['routes'];need(0<len(R)<=d['fleet_limit'],'fleet bound')
 hits=[];loads=[];distance=penalty=0;v=F(str(d['speed_quarter_km_per_minute']))*250000
 for seq in R:
  need(len(seq)>=3 and seq[0][0]==seq[-1][0]==0 and F(seq[0][1])==0,'depot start/end')
  ready=load=i=0
  for j,t in seq[1:]:
   t=F(t);need(type(j)==int and 0<=j<=N,'visit index')
   leg=d['road_mm'][i][j];distance+=leg
   need(t>=ready+leg/v,'chronology incl depot legs')
   i=j;ready=t
   if not j:need(load>0,'empty round');loads.append(load);load=0;continue
   r=sites[j-1];hits.append(j);ready+=F(r['service']);load+=r['parcels']
   need(load<=d['round_capacity'],'round capacity')
   a,b=map(F,r['window']);penalty+=max(0,a-t,t-b)
 need(sorted(hits)==list(range(1,N+1)),'visit once')
 f,w,p=[F(str(a))for a in d['weights']]
 obj=f*len(R)*d['fixed_cost']+w*distance/250000+p*penalty
 return dict(objective=float(obj),exact=str(obj),stations=N,delivered=len(cust),package_windows=d['explicit_windows'],walking_unit_mm=d['walking_unit_mm'],squared_error=0,minimum_sites=N,active=len(R),rounds=len(loads),max_round_load=max(loads),km=distance/1e6,soft_penalty_minutes=float(penalty))

def plan(d):
 tasks=d['tasks'];v=F(str(d['speed_quarter_km_per_minute']))*250000
 R=[];load=0
 for row in tasks:
  i=row['id']
  if load+row['parcels']>d['round_capacity']or not load:
   if load:path.append([0,str(t+d['road_mm'][j][0]/v)])
   path=[[0,0]];R.append(path);j=t=load=0
  t=max(F(row['window'][0]),t+d['road_mm'][j][i]/v);path.append([i,str(t)]);t+=F(row['service']);load+=row['parcels'];j=i
 path.append([0,str(t+d['road_mm'][j][0]/v)])
 return {'routes':R}
