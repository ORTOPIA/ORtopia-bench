"""Check all selected FIFO pickup/delivery route constraints from returned events."""
import math

def check_routes(d,routes,objective,tolerance=1e-5):
 if d.get("reservation_encoding")=="two_appointments_v1" and "nodes" not in d:
   from reservation_routes import view
   d=view(d)
 errors=[];peak=0.;count=0;seen=set();value=0.;N=d['nodes'];n=d['n'];end=2*n+1
 def test(group,v):
  nonlocal peak,count
  count+=1
  if not math.isfinite(v):raise ValueError('Nonfinite '+group)
  peak=max(peak,v)
  if v>tolerance:errors.append({'group':group,'violation':v})
 def finite(v):
  if not isinstance(v,(int,float)) or not math.isfinite(v):raise ValueError('Missing/nonfinite event number')
  return v
 def integral(t,a):
  distance=0.
  for lo,up,speed in d['zones']:distance+=max(0.,min(a,up)-max(t,lo))*speed
  distance+=max(0.,a-max(t,d['zones'][-1][1]))*d['zones'][-1][2]
  return distance
 try:
  test('fleet_limit',max(0.,len(routes)-d['K']))
  for route in routes:
   seq=route['sequence'];events=route['events']
   if len(seq)<4 or seq[0]!=0 or seq[-1]!=end or len(events)!=len(seq)-1 or len(set(seq[1:-1]))!=len(seq)-2:raise ValueError('Route endpoints, events or repeat node')
   if any(type(i) is not int or not 1<=i<=2*n for i in seq[1:-1]):raise ValueError('Invalid customer node')
   source_start=-finite(N[0]['s']);test('source_window',max(0.,N[0]['e']-source_start,source_start-N[0]['l']))
   picked=set();delivered=set();departure=0.;load=0.;profit=0.
   for a,b,event in zip(seq,seq[1:],events):
    if event['node']!=b:raise ValueError('Event node mismatch')
    arrival=finite(event['arrival']);service=finite(event['service_start']);newdep=finite(event['departure']);reported_load=finite(event['load'])
    test('travel_time_nonnegative',max(0.,departure-arrival));test('integrated_travel_distance',abs(integral(departure,arrival)-d['distance'][a][b]))
    test('service_after_arrival',max(0.,arrival-service));test('service_window',max(0.,N[b]['e']-service,service-N[b]['l']));test('service_duration',abs(newdep-service-N[b]['s']))
    if 1<=b<=n:
     if b in picked or b in seen:raise ValueError('Repeated request pickup')
     picked.add(b);seen.add(b);profit+=N[b]['profit'];load+=N[b]['q']
    elif n<b<=2*n:
     request=b-n
     if request not in picked or request in delivered:raise ValueError('Delivery without same-vehicle prior pickup')
     delivered.add(request);load-=N[request]['q']
    test('capacity',max(0.,-load,load-d['Q']));test('reported_load',abs(reported_load-load));departure=newdep
   if picked!=delivered or not picked:raise ValueError('Unpaired or empty service route')
   test('empty_return',abs(load));test('return_time',abs(finite(route['return_time'])-departure));test('route_profit',abs(finite(route['profit'])-profit))
   value+=profit-d['ct']*departure-d['fixed']
  test('objective',abs(value-finite(objective)))
 except (KeyError,IndexError,TypeError,ValueError,OverflowError) as exc:return {'passed':False,'errors':[str(exc)]}
 return {'passed':not errors,'complete_for_selected_tex':True,'checked':count,'max_violation':peak,'errors':errors[:100],'served_requests':len(seen),'objective_recomputed':value,'tolerance':tolerance}
