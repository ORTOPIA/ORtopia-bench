from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'portugal_sensor_waste'
ANSWER=PROJECT/'solutions'/'real'/'portugal_sensor_waste'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0497'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

BASE=DATA
def pin(pid):
 need(pid==PID,'identifier')
 return dict(input_path=str(INPUT),input_sha=sha(INPUT),decision_path=str(RESULT))
pid='P0497'


import gzip,itertools,zipfile

from collections import Counter

def data(d):
 p=DATA;a=p/d['cohort'];b=p/d['road_tables']
 for f in [a,b]:need(sha(f)==d['source']['verified_files'][f.name],'auxiliary data')
 points=rd(a)['points'];ids={t['id']:i+1 for i,t in enumerate(points)};road=json.loads(gzip.decompress(b.read_bytes()))
 return {t['id']:t for t in points},ids,road['duration_ds'],road['distance_dm']

def stats(t):
 h={int(j):v for j,v in t['increment_pct_counts'].items()};n=sum(h.values());f=t['fill_pct'];cap=t['capacity_l']
 need(0<=f<=100 and all(0<=j<100 and v>0 for j,v in h.items()),'observed percentages')
 return F(cap*f,100),F(cap*sum(j*v for j,v in h.items()),100*n),F(sum(v for j,v in h.items()if j+f>=100),n)

def design(d,trips):
 p,ids,ds,dm=data(d);rows=[];served=set()
 for groups in trips+[[]for _ in range(d['truck_count']-len(trips))]:
  visits=[];clock=0;load=0;last=0
  if groups:
   visits.append(['station_A',0,0,0])
   for n,path in enumerate(groups):
    for i in path:
     j=ids[i];clock+=ds[last][j];amt=stats(p[i])[0];load+=amt;served.add(i)
     visits.append([i,str(clock),str(amt),str(load)]);last=j;clock+=10*d['bin_service_seconds']
    clock+=ds[last][0];visits.append(['disposal_'+str(n+1),str(clock),0,0]);last=0;load=0;clock+=10*d['unload_seconds']
   visits.append(['station_B',str(clock),0,0])
  rows.append({'z':int(bool(groups)),'visits':visits,'bounds_ds':[clock,clock],'continuation':{'x_B_A_period_1':int(bool(groups)),'Q_A_period_1':0}})
 inv={}
 for i,t in p.items():
  amt,mean,risk=stats(t);b=int(i in served);open0=t['capacity_l']-amt;end=open0+b*amt-mean
  inv[str(i)]={'pattern':b,'level_selected':b,'I0_l':str(open0),'I1_l':str(end)}
 return dict(vehicles=rows,inventory=inv,horizon_work_ds=[min(t['bounds_ds'][0]for t in rows),max(t['bounds_ds'][1]for t in rows)],regular_terminal_visits_by_truck=[[]for _ in rows])

def evaluate(d,x,allow_boundary_test=False):
 p,ids,ds,dm=data(d);K=d['truck_count'];cap=d['capacity_loose_l'];H=d['shift_seconds']*10;dsps=d['disposal_occurrences_per_truck']
 need(len(p)==183 and K==2 and cap==20000 and dsps==22 and H==162000,'full scale')
 fixed,km,hour,emergency,overflow=[F(d[a+'_eur'])for a in ['fixed','per_km','per_hour','emergency','overflow']]
 need(0<=F(d['psi'])<=1 and min(km,hour,fixed,emergency,overflow)>0,'objective data')
 rows=x['vehicles'];need(len(rows)==K and set(x['inventory'])==set(map(str,p)),'decision dimensions')
 seen={};cost=0;loadlist=[];durations=[];bounds=[];links=[];qty={}
 for k,row in enumerate(rows):
  seq=row['visits'];z=row['z'];need(z in (0,1),'Eq46')
  keys=[m[0]for m in seq];need(len(set(keys))==len(keys),'Eq22-23 flow')
  legal=set(p)|{'station_A','station_B'}|{'disposal_'+str(j)for j in range(1,dsps+1)}
  need(set(keys)<=legal and (not seq or (keys[0]=='station_A'and keys[-1]=='station_B')),'Eq18-20 depot flow')
  last=None;ready=F(0);miles=0;load=F(0);actual=F(0);trip=[]
  for i,clock,q,Q in seq:
   clock,q,Q=map(F,(clock,q,Q));node=ids.get(i,0);need(0<=clock<=H and 0<=q<=Q<=cap,'Eq36,41,47')
   if last is not None:
    need(ready+ds[last][node]<=clock,'Eq40 time order');miles+=dm[last][node]
   if i in p:
    need(i not in seen,'Eq24 single visit');seen[i]=k;qty[i]=q
    need(load+q<=Q,'Eq38 cumulative load');actual+=q;trip.append(i)
    dwell=10*d['bin_service_seconds']
   elif i.startswith('disposal_'):
    need(Q==q==0,'Eq37 disposal')
    if trip:loadlist.append(actual)
    need(actual<=cap,'Eq8-9 known first-day load');actual=0;trip=[];dwell=10*d['unload_seconds']
   else:
    need(q==0 and (i=='station_A'or load+q<=Q),'Eq38 depot delivery')
    if i=='station_B':need(Q==0,'Eq55 empty return')
    dwell=0
   ready=clock+dwell;last=node;load=Q
  # Inactive Eq38 is implied by Q_i<=capacity, q_j<=Q_j.
  # Inactive Eq40 is implied by 0<=S_i<=mu_i, S_j>=0. Inactive nodes have zero values.
  a,b=map(F,row['bounds_ds']);length=F(seq[-1][1])-F(seq[0][1])if seq else 0
  need(0<=a<=length<=b<=H*z,'Eq42/43 duration')
  durations.append(length);bounds.append((a,b));cost+=fixed*z+km*F(miles,10000)+hour*length/36000
  nxt=row['continuation'];dep=nxt['x_B_A_period_1'];level=F(nxt['Q_A_period_1']);end=F(seq[-1][3])if seq else 0
  need(dep in(0,1) and dep==int(bool(seq)),'Eq21 depot continuity')
  need(level>=end and level==0,'Eq39 incoming load and empty exterior witness')
  links.append(dict(vehicle=k,end_arrival=int(bool(seq)),next_departure=dep,final_Q=end,next_Q_original_source=level))
 lo,hi=map(F,x['horizon_work_ds']);need(all(0<=lo<=a<=b<=hi for a,b in bounds),'Eq44/45')
 terminal=x['regular_terminal_visits_by_truck'];tail=[i for v in terminal for i in v]
 need(len(terminal)==K and set(tail)<=set(p)and len(set(tail))==len(tail),'terminal allocation')
 risk=F(0);terminal_freq={};visits=0;informative=0;hist=0
 for i,t in p.items():
  key=str(i);item=x['inventory'][key];c=item['pattern'];lev=item['level_selected'];w=t['capacity_l'];f,mean,pr=stats(t);hist+=sum(t['increment_pct_counts'].values())
  need(c in (0,1) and lev in (0,1) and (i in seen)==bool(c)==bool(lev),'Eq27/28/32 pattern and level')
  start,end=F(item['I0_l']),F(item['I1_l']);q=qty.get(i,0)
  need(start==w-f and end==start+q-mean and min(start,end)>=0 and -start<=w*c,'Eq29-31 inventory')
  for k in range(K):
   y=int(seen.get(i)==k);u=q*y
   need(w*lev-start-2*w*(1-y)<=u<=w*lev-start+w*(1-y)and u<=2*w*y,'Eq33-35 level quantity')
  p0=int(start<=0);p1=F(0)if c or p0 else pr
  informative+=pr>0;visits+=c;terminal_freq[key]=p1
  risk+=(overflow+emergency*(1-c))*p0+(overflow+emergency*(1-int(i in tail)))*p1
 terminal_mass=sum(terminal_freq.values())
 # A different exterior service convention changes the value by at most this amount.
 # With zero upper bound, Eq15 is numerically identical for every extension.
 sensitivity=emergency*terminal_mass
 if not allow_boundary_test:need(not tail,'archive specifies no regular terminal visits')
 total=cost+risk
 return dict(objective=float(total),objective_exact=total,RC=cost,ESOEDC=risk,ERFC=0,load_l=loadlist,shift_seconds=[float(v/10)for v in durations],period_links=links,points=len(p),served=visits,increment_pairs=hist,positive_support=informative,terminal_risk=terminal_mass,possible_terminal_variation=sensitivity,independent_of_terminal_y=sensitivity==0,terminal_coefficients={i:-emergency*v for i,v in terminal_freq.items()if v})



import datetime as dt

from collections import defaultdict

from decimal import Decimal

from functools import lru_cache

def validate_exterior(d):
 h=d['fixed_exterior'];day=h['history_day']
 need(d==rd(INPUT),'registered instance')
 p,ids,ds,dm=data(d);cover=[];vehicles=[];loads=[]
 for k,plan in enumerate(h['plan']):
  need(len(plan['trips'])<=d['disposal_occurrences_per_truck'],'repeated disposal limits')
  t=last=0;clock=[];v=[];pickup=[]
  for a,trip in enumerate(plan['trips'],1):
   q=0
   for i in trip:
    j=ids[i];q+=p[i]['capacity_l'];t+=ds[last][j]
    need(q<=d['capacity_loose_l'],'exterior worst-case volume')
    clock.append([i,t,q]);last=j;t+=d['bin_service_seconds']*10;pickup.append(i)
   t+=ds[last][0];last=0;clock.append(['disposal_'+str(a),t,0]);t+=d['unload_seconds']*10
   loads.append(q);v.append(q)
  need(clock==plan['service_start_and_load_ds'] and v==plan['full_bin_departure_loads_l'] and t==plan['return_ds']<=10*d['shift_seconds'],'exterior clocks and capacity')
  cover+=pickup;vehicles.append(pickup)
 need(len(cover)==len(set(cover))and sorted(cover)==sorted(i for stamp,i in h['observation']['events']),'complete observed shift')
 # Every active route in the one-source/one-destination graph has one terminal
 # arrival by (18) and (22). Each absent route has none. Eq55 empties each at B.
 # Both start labels point to the same location, so every arrival vector can use
 # exactly the same next-day service clocks, stops and truck assignment.
 extensions={}
 for mask in itertools.product([0,1],repeat=d['truck_count']):
  links=[]
  for k,arrival in enumerate(mask):
   has_work=bool(vehicles[k]);begin='B' if arrival else ('A'if has_work else None)
   depart=int(begin=='B');Q_A=Q_B=0
   need(depart==arrival and Q_A>=Q_B,'Eq21 or Eq39')
   links.append(dict(truck=k,arrival_B=arrival,start=begin,departure_B=depart,end='C'if begin else None,Q_B_0=Q_B,Q_A_1=Q_A,zero_transfer=bool(arrival and not has_work)))
  extensions[''.join(map(str,mask))]=links
 return vehicles,dict(day=day,planned_stops=cover,shift_ds=[a['return_ds']for a in h['plan']],max_full_load_l=max(loads,default=0),full_loads_l=loads,extensions=extensions)

def compressed(x):
 y=copy.deepcopy(x);y.pop('regular_terminal_visits_by_truck')
 for truck in y['vehicles']:truck.pop('continuation')
 return y

def check(d,x):
 need(set(x)=={'vehicles','inventory','horizon_work_ds'}and all(set(q)=={'z','visits','bounds_ds'}for q in x['vehicles']),'terminal schedule is not a decision')
 fixed_visits,proof=validate_exterior(d);y=copy.deepcopy(x)
 mask=''.join(str(int(bool(v['visits'])))for v in x['vehicles'])
 links=proof['extensions'][mask]
 for w,link in zip(y['vehicles'],links,strict=True):
  # The original day checker consumes the Eq21 count at B and Eq39 load at A.
  w['continuation']=dict(x_B_A_period_1=link['departure_B'],Q_A_period_1=link['Q_A_1'])
 y['regular_terminal_visits_by_truck']=fixed_visits
 a=evaluate(d,y,True);a['exterior_assignment']=proof['planned_stops'];a['chosen_links']=links
 a['terminal_is_fixed_input']=True
 return a
