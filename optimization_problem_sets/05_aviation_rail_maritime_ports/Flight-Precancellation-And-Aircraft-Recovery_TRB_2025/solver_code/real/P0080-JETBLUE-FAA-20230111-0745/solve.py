from pathlib import Path
from itertools import product
from fractions import Fraction as F
import json
q=Path(__file__).resolve().parent
def solve(data,swap=True):
 trips=data['flights'];codes=sorted(trips);tails=sorted(data['aircraft']);bases=sorted(data['end_targets']);N=len(codes);full=(1<<N)-1
 rows={}
 for tail in tails:
  a=data['aircraft'][tail];routes=[]
  def walk(site,at,used,seq,pen):
   routes.append({'legs':seq,'mask':used,'end':site,'cost':pen})
   for idx,code in enumerate(codes):
    f=trips[code]
    if used>>idx&1 or code not in a['eligible'] or f['origin']!=site or (not swap and f['tail']!=tail):continue
    for delay in data['delay_grid']:
     dep=f['depart']+delay;arr=f['arrival']+delay
     if dep>=at and arr<=data['horizon']:
      walk(f['destination'],arr+data['turn'],used|(1<<idx),seq+[[code,delay]],pen+delay+data['cost']['swap']*(f['tail']!=tail))
  walk(a['origin'],a['release'],0,[],0);rows[tail]=routes
 rec={};ss=data['scenarios'];airportset=sorted({f['origin'] for f in trips.values()})
 for name,sc in ss.items():
  basezero=(0,)*len(bases);dp={(0,basezero):(0,[])}
  for tail in tails:
   opt={}; 
   for ix,r in enumerate(rows[tail]):
    if any(sc['start']<=trips[c]['depart']+trips[c]['prior_taxi']+h<sc['end'] for c,h in r['legs']):continue
    key=r['mask'],r['end']
    if key not in opt or r['cost']<opt[key][0]:opt[key]=(r['cost'],ix)
   options=list(opt.items())+[((0,None),(0,None))];nd={}
   for (m,cnt),(val,chosen) in dp.items():
    for (rm,site),(pen,ix) in options:
     if m&rm:continue
     newcount=tuple(min(data['end_targets'][b],cnt[k]+int(site==b)) for k,b in enumerate(bases));key=(m|rm,newcount)
     if key not in nd or val+pen<nd[key][0]:nd[key]=val+pen,chosen+[ix]
   dp=nd
  cheapest={}
  for (m,cnt),(val,chosen) in dp.items():
   penalty=sum(data['end_targets'][b]-cnt[i] for i,b in enumerate(bases))*data['cost']['base']
   if m not in cheapest or val+penalty<cheapest[m][0]:cheapest[m]=(val+penalty,chosen)
  rec[name]=cheapest
 byx=[]
 for x in range(full+1):
  scinfo=[];val=F(data['cost']['advance']*x.bit_count())
  for name,sc in ss.items():
   opt=min(((full^x^mask).bit_count()*data['cost']['realtime']+v,mask,selected) for mask,(v,selected) in rec[name].items() if mask&x==0)
   val+=F(*sc['probability'])*opt[0];scinfo.append((name,opt))
  byx.append((val,x,scinfo))
 obj,x,policy=min(byx,key=lambda z:z[:2]);out={}
 for name,(v,mask,selections) in policy:
  out[name]=dict(recourse=v,operated=[c for k,c in enumerate(codes) if mask>>k&1],routes={tail:rows[tail][ix] if ix is not None else None for tail,ix in zip(tails,selections)})
 independent_x=sum(F(*ss[n]['probability'])*min((trip[1].bit_count()*data['cost']['advance']+dict(trip[2])[n][0]) for trip in byx) for n in ss)
 return dict(objective=str(obj),bound=str(obj),advance_cancelled=[c for k,c in enumerate(codes) if x>>k&1],policy=out,scenario_specific_precancel=str(independent_x),feasible_physical_routes_by_tail={t:len(rows[t]) for t in tails},original_variables=N+len(ss)*(N+sum(map(len,rows.values()))+len(bases)),gross_original_rows=len(ss)*(N+len(tails)+len(bases)+len(airportset)),all_first_stage_objectives={str(x):str(v) for v,x,_ in byx})
if __name__=='__main__':
 d=json.loads((q/'instance.json').read_bytes());z=solve(d);(Path('/export')/'solution.json').write_text(json.dumps(z,indent=2)+'\n')
