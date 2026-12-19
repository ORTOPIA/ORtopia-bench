"""Nonanticipating ten-minute LIFO block dispatch with finite dock calendars."""
import argparse,json,pathlib,math,time,collections,copy
from selected_model_check import check_plan
class BudgetExpired(Exception): pass

def private_dispatch_calendar(ports):
    from bisect import bisect_left, bisect_right, insort
    import math
    def slot(factory,earliest,duration):
        best=(math.inf,0)
        for port,calendar in enumerate(ports[factory]):
            pos=max(0,bisect_right(calendar,(earliest,math.inf))-1)
            value=earliest
            while pos<len(calendar):
                a,b=calendar[pos]
                if value+duration<=a+1e-8:break
                value=max(value,b);pos+=1
            if value<best[0]:best=(value,port)
        return best
    def latest(factory,finish,duration):
        best=-math.inf
        for calendar in ports[factory]:
            t=finish-duration
            pos=bisect_left(calendar,(finish-1e-8,-math.inf))-1
            while pos>=0:
                a,b=calendar[pos]
                if b<=t+1e-8:break
                t=a-duration;pos-=1
            best=max(best,t)
        return best
    def reserve(factory,port,start,end):
        insort(ports[factory][port],(start,end))
    return slot,latest,reserve


def choose_truck(vehicles,travel,dist,stamp,pickup,delivery,loading,unloading,block,penalty,slot,latest):
    # For a given current location, distance is fixed and delivery completion is
    # nondecreasing in truck availability. Latest pickup bounds recover every tie,
    # so the original index-based vehicle selection is preserved.
    groups={}
    for j,v in enumerate(vehicles):
        loc=v['location']
        if loc not in groups or v['available_seconds']<groups[loc]:
            groups[loc]=v['available_seconds']
    candidates=[]
    for loc,earliest in groups.items():
        travel_to_hub=travel[loc][pickup];linehaul=travel[pickup][delivery]
        ps,_=slot(pickup,max(stamp,earliest)+travel_to_hub,loading)
        ds,_=slot(delivery,ps+loading+linehaul,unloading)
        finish=ds+unloading;limit=latest(pickup,ds-linehaul,loading)-travel_to_hub
        vi=next(j for j,v in enumerate(vehicles) if v['location']==loc and max(stamp,v['available_seconds'])<=limit+1e-8)
        depart=max(stamp,vehicles[vi]['available_seconds']);pa=depart+travel_to_hub;ps,pp=slot(pickup,pa,loading)
        da=ps+loading+linehaul;ds,dp=slot(delivery,da,unloading)
        if abs(ds+unloading-finish)>1e-7:raise ValueError('Earliest finish tie reconstruction failed')
        extra=dist[loc][pickup]+dist[pickup][delivery]
        tardy=sum(max(0,finish-o['deadline_seconds'])/3600 for o in block)
        candidates.append((penalty*tardy+extra/len(vehicles),finish,extra,vi,depart,pa,ps,pp,da,ds,dp))
    return min(candidates)


def _solve_with_budget(data,time_limit):
    if not math.isfinite(time_limit) or time_limit<=0: raise ValueError('time_limit must be finite and positive')
    started=time.monotonic();d=data['model_data'];orders={o['id']:o for o in d['orders']};vehicles=copy.deepcopy(d['vehicles']);dist=d['distance'];travel=d['travel_seconds'];ports={f:[[] for _ in range(n)] for f,n in d['dock_capacity'].items()};routes={v['id']:[] for v in vehicles};assignments={};parent_completion={};total_distance=0.
    def checkpoint():
        if time.monotonic()-started>=time_limit: raise BudgetExpired()
    slot,latest,reserve=private_dispatch_calendar(ports)
    by_epoch=collections.defaultdict(list)
    for o in orders.values():by_epoch[int(math.ceil(o['release_seconds']/d['decision_seconds']))].append(o)
    for ep,arrivals in sorted(by_epoch.items()):
        checkpoint()
        now=ep*d['decision_seconds'];buckets=collections.defaultdict(list)
        for o in arrivals:buckets[(o['pickup'],o['delivery'])].append(o)
        blocks=[]
        for (p,q),items in buckets.items():
            pack=[];load=0.
            for o in sorted(items,key=lambda z:z['deadline_seconds']):
                if load+o['quantity']>d['vehicle_capacity']+1e-9:
                    blocks.append(pack);pack=[];load=0
                pack.append(o);load+=o['quantity']
            if pack:blocks.append(pack)
        blocks.sort(key=lambda b:min(o['deadline_seconds']-travel[o['pickup']][o['delivery']]-o['load_seconds']-o['unload_seconds'] for o in b))
        for block in blocks:
            checkpoint()
            pickup=block[0]['pickup'];delivery=block[0]['delivery'];lt=sum(o['load_seconds'] for o in block)+d['gate_seconds'];ut=sum(o['unload_seconds'] for o in block)+d['gate_seconds'];choices=[]
            chosen=choose_truck(vehicles,travel,dist,now,pickup,delivery,lt,ut,block,d['lambda'],slot,latest)
            score,finish,extra,vi,depart,pa,ps,pp,da,ds,dp=chosen;v=vehicles[vi]
            reserve(pickup,pp,ps,ps+lt);reserve(delivery,dp,ds,finish)
            plan={'epoch':ep,'departure_seconds':depart,'from':v['location'],'pickup':pickup,'delivery':delivery,'pickup_arrival':pa,'pickup_service_start':ps,'pickup_service_end':ps+lt,'pickup_dock':pp,'delivery_arrival':da,'delivery_service_start':ds,'delivery_service_end':finish,'delivery_dock':dp,'distance_km':extra,'pickup_order':[o['id'] for o in block],'delivery_order':[o['id'] for o in reversed(block)],'load':sum(o['quantity'] for o in block)}
            routes[v['id']].append(plan)
            for o in block:assignments[o['id']]={'vehicle':v['id'],'epoch':ep,'completion_seconds':finish};parent_completion[o['parent_id']]=max(parent_completion.get(o['parent_id'],0),finish)
            v['location']=delivery;v['available_seconds']=finish;total_distance+=extra
    # Independent replay checks quantities, stacks, real travel, release, and ports.
    errors=[];seen=[];replay_dist=0.;max_load=0.
    for v in d['vehicles']:
        checkpoint()
        last=0.;loc=v['location']
        for b in routes[v['id']]:
            checkpoint()
            if b['departure_seconds']+1e-7<max(last,b['epoch']*d['decision_seconds']):errors.append('departure')
            if abs(b['pickup_arrival']-b['departure_seconds']-travel[loc][b['pickup']])>1e-5:errors.append('pickup travel')
            if abs(b['delivery_arrival']-b['pickup_service_end']-travel[b['pickup']][b['delivery']])>1e-5:errors.append('delivery travel')
            if b['pickup_service_start']<b['pickup_arrival']-1e-7 or b['delivery_service_start']<b['delivery_arrival']-1e-7:errors.append('dock before arrival')
            stack=[];load=0.
            for oid in b['pickup_order']:
                o=orders[oid];seen.append(oid);stack.append(oid);load+=o['quantity'];max_load=max(max_load,load)
                if load>v['capacity']+1e-7 or o['release_seconds']>b['epoch']*d['decision_seconds']+1e-7:errors.append('capacity/release')
            for oid in b['delivery_order']:
                if not stack or stack.pop()!=oid:errors.append('LIFO')
                load-=orders[oid]['quantity']
            if stack or abs(load)>1e-7:errors.append('load balance')
            replay_dist+=dist[loc][b['pickup']]+dist[b['pickup']][b['delivery']];last=b['delivery_service_end'];loc=b['delivery']
    for f,calendars in ports.items():
        for cal in calendars:
            for a,b in zip(cal,cal[1:]):
                if a[1]>b[0]+1e-7:errors.append('overlapping dock')
    if collections.Counter(seen)!=collections.Counter(orders.keys()):errors.append('task coverage')
    parents={o['id']:o for o in d['parent_orders']};totals=collections.defaultdict(float)
    for o in orders.values():totals[o['parent_id']]+=o['quantity']
    if any(abs(totals[p]-o['quantity'])>1e-7 for p,o in parents.items()):errors.append('parent quantities')
    overtime=sum(max(0,parent_completion[p]-o['deadline_seconds'])/3600 for p,o in parents.items());objective=d['lambda']*overtime+replay_dist/len(vehicles)
    result = {'status':'feasible_heuristic','objective_value':objective,'best_bound':0,'mip_gap':None,'runtime_seconds':time.monotonic()-started,'configured_time_limit_seconds':time_limit,'algorithm':'constructive_LIFO_heuristic','total_overtime_hours':overtime,'total_distance_km':replay_dist,'mean_vehicle_distance_km':replay_dist/len(vehicles),'latest_completion_hours':max(parent_completion.values())/3600,'routes':routes,'assignments':assignments,'parent_completion_seconds':parent_completion,'validation':{'passed':not errors,'errors':errors[:30],'original_orders_completed':len(parent_completion),'transport_lots_completed':len(seen),'vehicle_count':len(vehicles),'maximum_load':max_load,'parent_quantity_preserved':not any(abs(totals[p]-o['quantity'])>1e-7 for p,o in parents.items()),'distance_recomputed':replay_dist,'all_dock_capacities_checked':True,'release_time_nonanticipation_checked':True,'LIFO_replayed':True},'optimality_scope':'Constructive rolling dispatch feasible result, not proved optimal; original soft deadlines may be exceeded and are penalized.'}
    result['legacy_validation']=result['validation']
    result['validation']=check_plan(data,result,checkpoint)
    return result

def solve(data,time_limit=3600):
    started=time.monotonic()
    try:return _solve_with_budget(data,time_limit)
    except BudgetExpired:return {'status':'time_limit_no_complete_solution','objective_value':None,'runtime_seconds':time.monotonic()-started,'configured_time_limit_seconds':time_limit,'validation':{'passed':False},'reason':'Computation budget expired before a complete validated plan; no complete solution claimed.'}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--instance',required=True);ap.add_argument('--output',required=True);ap.add_argument('--time-limit',type=float,default=3600);a=ap.parse_args();r=solve(json.loads(pathlib.Path(a.instance).read_text('utf-8-sig')),a.time_limit);pathlib.Path(a.output).write_text(json.dumps(r,ensure_ascii=False,indent=2,allow_nan=False),encoding='utf-8')
