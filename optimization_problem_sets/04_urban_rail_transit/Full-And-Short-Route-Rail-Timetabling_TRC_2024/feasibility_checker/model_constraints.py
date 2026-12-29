"""Independent full OD/class-flow and common timetable feasibility replay."""
import math
import numpy as np

def check_solution(d,r,tolerance=1e-5):
 violations=[];worst=0.;checked=0
 def eq(label,a,b):
  nonlocal worst,checked
  aa=np.asarray(a,dtype=float);bb=np.asarray(b,dtype=float)
  if not np.isfinite(aa).all() or not np.isfinite(bb).all():raise ValueError('Nonfinite '+label)
  err=float(np.max(np.abs(aa-bb),initial=0.));worst=max(worst,err);checked+=int(aa.size)
  if err>tolerance:violations.append(label)
 def le(label,a,b):
  aa=np.asarray(a,dtype=float);bb=np.asarray(b,dtype=float)
  if not np.isfinite(aa).all() or not np.isfinite(bb).all():raise ValueError('Nonfinite '+label)
  eq(label,np.maximum(aa-bb,0),0)
 n=int(d['n']);cap=float(d['capacity']);starts=[np.asarray(a,dtype=float) for a in r['departures']];patterns=[np.asarray(a,dtype=float) for a in r['short_patterns']]
 if len(starts)!=2 or len(patterns)!=2:raise ValueError('Two directions required')
 off=np.asarray(d['offsets'],dtype=float);dwell=np.asarray(d['dwell'],dtype=float)
 for x in range(2):
  if len(starts[x])!=len(d['departure_bounds'][x]) or patterns[x].shape!=starts[x].shape:raise ValueError('Incomplete service decisions')
  eq('offset_definition',off[x],np.r_[0,np.cumsum(np.asarray(d['running_times'][x])+dwell[x,1:])])
  le('departure_lower',np.asarray(d['departure_bounds'][x])[:,0],starts[x]);le('departure_upper',starts[x],np.asarray(d['departure_bounds'][x])[:,1])
  le('headway_lower',d['head_min'],np.diff(starts[x]));le('headway_upper',np.diff(starts[x]),d['head_max'])
  eq('binary_pattern',patterns[x],np.round(patterns[x]));le('binary_lower',0,patterns[x]);le('binary_upper',patterns[x],1)
 counts=list(map(len,starts));total=sum(counts);services=r['services'];links=r['connections']
 if len(services)!=total:raise ValueError('Missing services')
 pred={};succ={}
 for link in links:
  u,v=link['from'],link['to']
  if not isinstance(u,int) or not isinstance(v,int) or not(0<=u<total and 0<=v<total):raise ValueError('Invalid link index')
  if u in succ or v in pred:violations.append('matching_degree')
  succ[u]=v;pred[v]=u
 for u,s in enumerate(services):
  x=0 if u<counts[0] else 1;train=u if x==0 else u-counts[0];short=bool(patterns[x][train]);a,b=d['short_sections'][x] if short else (0,n-1)
  if (s['direction'],s['train'],s['short'],s['passenger_start'],s['passenger_end'])!=(x,train,short,a,b):violations.append('service_identity')
  physical=lambda i:i if x==0 else n-1-i
  first=a if not short or u in pred or physical(a) in d['depot_stations'] else 0
  last=b if not short or u in succ or physical(b) in d['depot_stations'] else n-1
  eq('deadhead_start',s['physical_start'],first);eq('deadhead_end',s['physical_end'],last)
  eq('service_start',s['arrival_start'],starts[x][train]+off[x,first]-dwell[x,first]);eq('service_end',s['departure_end'],starts[x][train]+off[x,last])
 for link in links:
  s,t=services[link['from']],services[link['to']]
  phys=lambda z,i:i if z['direction']==0 else n-1-i
  if s['direction']==t['direction'] or s['short']!=t['short'] or phys(s,s['physical_end'])!=phys(t,t['physical_start']):violations.append('turn_direction_type_location')
  gap=t['arrival_start']-s['departure_end'];eq('turn_reported',link['turn_time'],gap);le('turn_min',d['turn_min'],gap);le('turn_max',gap,d['turn_max'])
 eq('fleet_identity',r['fleet_used'],total-len(links));le('fleet_limit',r['fleet_used'],d['fleet_limit'])
 if len(r['scenario_solutions'])!=len(d['scenarios']):raise ValueError('Missing scenarios')
 objective=0.;edges=np.asarray(d['slot_edges'],dtype=float)
 for input_s,sol_s in zip(d['scenarios'],r['scenario_solutions']):
  if input_s['name']!=sol_s['name']:raise ValueError('Scenario order/name mismatch')
  eq('scenario_probability',sol_s['probability'],input_s['probability']);components=[0.,0.,float(r['fleet_used'])]
  if len(sol_s['directions'])!=2:raise ValueError('Missing scenario direction')
  for x,out in enumerate(sol_s['directions']):
   k=counts[x];a,b=d['short_sections'][x];events={(int(e['train']),int(e['station'])):e for e in out['events']}
   if len(events)!=k*n or len(out['events'])!=k*n or set(events)!={(j,i) for j in range(k) for i in range(n)}:raise ValueError('Incomplete or duplicate OD events')
   arrival=np.asarray(input_s['od_by_slot'][x],dtype=float);onboard=np.zeros((k,n));delivered=0.;final=0.;transfers=0.;z1=0.;z2=0.;maxload=0.
   def cumulative(t,i):
    fractions=np.clip((t-edges[:-1])/(edges[1:]-edges[:-1]),0,1)
    return (arrival[:,i,:]*fractions[:,None]).sum(axis=0)
   for i in range(n):
    alight=onboard[:,i].copy();onboard[:,i]=0.;delivered+=float(alight.sum());transfer=np.zeros((k,n))
    if i==b:
     for j in range(k):
      if patterns[x][j]:transfer[j]=onboard[j];onboard[j]=0.
     transfers+=float(transfer.sum())
    before=onboard.sum(axis=1);queues=np.zeros((3,n));last_cumulative=np.zeros(n)
    for j in range(k):
     e=events[(j,i)];departure=starts[x][j]+off[x,i];eq('event_direction',e['direction'],x);eq('departure_recurrence',e['departure'],departure)
     cumulative_now=cumulative(departure,i);g=cumulative_now-last_cumulative;last_cumulative=cumulative_now;le('nonnegative_external',0,g)
     direct=np.zeros(n);other=g.copy();next_full=next((jj for jj in range(j+1,k) if not patterns[x][jj]),-1);xi=0.
     if a<=i<b:
      direct[i+1:b+1]=g[i+1:b+1];other[i+1:b+1]=0.
      if patterns[x][j] and next_full>=0:
       arg=d['choice_k1']*(before[j]-before[next_full])/cap
       xi=d['choice_k2']/(1+math.exp(max(-700,min(700,float(arg)))))
     queues[0]+=direct;queues[1]+=(1-xi)*other+transfer[j];queues[2]+=xi*other
     eq('new_external',e['new_arrivals'],g.sum());eq('destination_alighting',e['destination_alighting'],alight[j]);eq('transfer_alighting',e['transfer_alighting'],transfer[j].sum());eq('load_before',e['load_before'],before[j]);eq('choice_logit',e['xi'],xi);eq('next_full',e['next_full'],next_full)
     eligible_classes=([0,2] if patterns[x][j] else [0,1,2]) if ((not patterns[x][j]) or a<=i<b) and i<n-1 else []
     boarding=np.asarray(e['boarded_by_class'],dtype=float)
     if boarding.shape!=(3,n):raise ValueError('Missing OD/class boarding decisions')
     le('boarding_nonnegative',0,boarding);le('boarding_queue_bound',boarding,queues)
     for c in range(3):
      if c not in eligible_classes:eq('ineligible_boarding',boarding[c],0)
     eligible=float(queues[eligible_classes].sum()) if eligible_classes else 0.;required=min(cap-before[j],eligible)
     eq('saturated_boarding',boarding.sum(),required);eq('eligible_waiting',e['eligible_waiting'],eligible);eq('boarded_total',e['boarded'],boarding.sum())
     queues-=boarding;onboard[j]+=boarding.sum(axis=0);load=onboard[j].sum();le('class_queue_nonnegative',0,queues);le('OD_onboard_nonnegative',0,onboard[j]);le('capacity',load,cap)
     eq('load_after',e['load_after'],load);eq('queue_after',e['queue_after'],queues.sum());eq('stranded',e['stranded_eligible'],eligible-required);maxload=max(maxload,float(load));z2+=eligible-required
     if i<n-1:z1+=max(0.,load/cap-d['load_ub'])+d['underload_weight']*max(0.,d['load_lb']-load/cap)
    late=arrival[:,i,:].sum(axis=0)-last_cumulative;le('late_arrivals',0,late);final+=float(queues.sum()+late.sum())
   remaining=float(onboard.sum());external=float(arrival.sum());eq('global_OD_conservation',external,delivered+final+remaining);eq('terminal_onboard',remaining,0)
   for name,value in [('external_arrivals',external),('delivered',delivered),('final_queues',final),('remaining_onboard',remaining),('transfers',transfers),('max_load',maxload),('Z1',z1),('Z2',z2)]:eq('direction_'+name,out[name],value)
   components[0]+=z1;components[1]+=z2
  eq('objective_components',sol_s['components'],components);cost=sum(w*z/j for w,z,j in zip(d['weights'],components,d['normalizers']))/sum(d['weights']);eq('scenario_cost',sol_s['objective_value'],cost);objective+=input_s['probability']*cost
 eq('objective',r['objective_value'],objective)
 return {'passed':not violations,'violations':violations[:30],'maximum_violation':worst,'checked_values':checked,'objective_recomputed':objective,'complete_for_tex_model':True,'method':'Independent timetable, vehicle-link and full destination/class passenger-flow replay; arbitrary feasible boarding allocations accepted.'}
