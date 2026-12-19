"""Replay all constraints of the selected finite LIFO event model."""
import collections
import math


class InfeasiblePlan(ValueError):
    """An evaluated route, stack, time or cost violates a selected-model row."""


def assess_plan(data, candidate):
    try:
        return check_plan(data, candidate)
    except InfeasiblePlan as failure:
        return dict(passed=False, complete_for_selected_tex=True, violation=str(failure))


def check_plan(data, result, checkpoint=lambda: None, tolerance=1e-6):
    d = data['model_data']
    equation_failure = ValueError
    def number(x):
        if isinstance(x, bool) or not isinstance(x, (int, float)) or not math.isfinite(x):
            raise ValueError('Missing or nonfinite event value')
        return float(x)
    def eq(a, b, label):
        if abs(number(a)-number(b)) > tolerance * max(1, abs(a), abs(b)):
            raise equation_failure(label)
    def ge(a, b, label):
        if number(a) < number(b)-tolerance:
            raise equation_failure(label)
    def unique(items):
        answer = {x['id']: x for x in items}
        if len(answer) != len(items): raise ValueError('Duplicate input ID')
        return answer
    lots=unique(d['orders']); parents=unique(d['parent_orders']); fleet=unique(d['vehicles'])
    if not fleet: raise ValueError('Empty fleet')
    eq(d['decision_seconds'],600,'Dispatch epoch duration')
    routes=result['routes']
    if set(routes)!=set(fleet): raise InfeasiblePlan('Missing or extra vehicle routes')
    if set(result['assignments'])!=set(lots): raise InfeasiblePlan('Missing or extra lot assignments')
    if set(result['parent_completion_seconds'])!=set(parents): raise InfeasiblePlan('Missing or extra parent completions')
    total=collections.defaultdict(float)
    for lot in lots.values():
        if number(lot['quantity'])<=0: raise ValueError('Nonpositive lot')
        parent=parents[lot['parent_id']]; total[lot['parent_id']]+=lot['quantity']
        for field in ['pickup','delivery']:
            if lot[field]!=parent[field]: raise ValueError('Lot/parent endpoint mismatch')
        eq(lot['deadline_seconds'],parent['deadline_seconds'],'Parent deadline')
        ge(lot['load_seconds'],0,'Loading duration');ge(lot['unload_seconds'],0,'Unloading duration')
    for pid,parent in parents.items(): eq(total[pid],parent['quantity'],'Parent quantity conservation')
    calendars=collections.defaultdict(list); picked=[]; delivered=[]; completions={}; distance=0.; max_load=0.
    ge(d['gate_seconds'],0,'Gate duration')
    equation_failure = InfeasiblePlan
    for vid,v in fleet.items():
        checkpoint();loc=v['location'];last=number(v['available_seconds']);previous_epoch=-1
        stack=[];load=0.
        for block in routes[vid]:
            checkpoint()
            for field in ['departure_seconds','pickup_arrival','pickup_service_start','pickup_service_end','delivery_arrival','delivery_service_start','delivery_service_end','distance_km','load']:
                number(block[field])
            epoch=number(block['epoch'])
            if epoch!=int(epoch) or epoch<previous_epoch: raise InfeasiblePlan('Dispatch epoch domain/order')
            previous_epoch=epoch
            if block['from']!=loc: raise InfeasiblePlan('Vehicle location continuity')
            pp,dd=block['pickup'],block['delivery'];pa,ps,pe=[block['pickup_'+f] for f in ['arrival','service_start','service_end']];da,ds,de=[block['delivery_'+f] for f in ['arrival','service_start','service_end']]
            ge(block['departure_seconds'],max(last,epoch*d['decision_seconds']),'Initial availability/committed epoch')
            ge(pa,block['departure_seconds']+number(d['travel_seconds'][loc][pp]),'Initial/intervisit pickup travel')
            ge(da,pe+number(d['travel_seconds'][pp][dd]),'Delivery travel')
            ge(ps,pa,'Pickup starts after arrival');ge(ds,da,'Delivery starts after arrival')
            if not block['pickup_order'] or not block['delivery_order']: raise InfeasiblePlan('Empty generated service block')
            pickup_duration=number(d['gate_seconds']);delivery_duration=number(d['gate_seconds'])
            for oid in block['pickup_order']:
                lot=lots[oid]
                if lot['pickup']!=pp: raise InfeasiblePlan('Pickup endpoint')
                ge(ps,lot['release_seconds'],'Pickup release');ge(epoch,math.ceil(lot['release_seconds']/600),'Nonanticipating dispatch')
                ge(ps,epoch*600,'Pickup dispatch time')
                pickup_duration+=number(lot['load_seconds']);stack.append(oid);picked.append(oid);load+=lot['quantity'];max_load=max(max_load,load)
                ge(load,0,'Load lower bound');ge(v['capacity'],load,'Vehicle capacity')
            eq(block['load'],load,'Reported block load')
            for oid in block['delivery_order']:
                lot=lots[oid]
                if lot['delivery']!=dd or not stack or stack.pop()!=oid: raise InfeasiblePlan('Delivery endpoint/LIFO/same vehicle')
                delivered.append(oid);load-=lot['quantity'];ge(load,0,'Load lower bound');ge(v['capacity'],load,'Vehicle capacity')
                delivery_duration+=number(lot['unload_seconds']);completions[lot['parent_id']]=max(completions.get(lot['parent_id'],-math.inf),de)
                assignment=result['assignments'][oid]
                if assignment['vehicle']!=vid: raise InfeasiblePlan('Assignment vehicle')
                eq(assignment['epoch'],epoch,'Assignment epoch');eq(assignment['completion_seconds'],de,'Lot completion at service end')
            if stack: raise InfeasiblePlan('Nonempty stack after block')
            eq(load,0,'Terminal empty load');eq(pe-ps,pickup_duration,'Pickup service duration');eq(de-ds,delivery_duration,'Delivery service duration')
            for factory,kind,start,end in [(pp,'pickup',ps,pe),(dd,'delivery',ds,de)]:
                dock=number(block[kind+'_dock'])
                # Serialized zero-based dock j represents the model index j+1.
                if dock!=int(dock) or not 0<=dock<d['dock_capacity'][factory]: raise InfeasiblePlan('Dock index domain')
                calendars[factory,int(dock)].append((start,end))
            added=number(d['distance'][loc][pp])+number(d['distance'][pp][dd]);eq(block['distance_km'],added,'Route distance')
            distance+=added;last=de;loc=dd
        if stack: raise InfeasiblePlan('Final stack not empty')
    if collections.Counter(picked)!=collections.Counter(lots.keys()) or collections.Counter(delivered)!=collections.Counter(lots.keys()): raise InfeasiblePlan('Exactly one pickup and delivery per lot')
    for intervals in calendars.values():
        checkpoint();intervals.sort()
        for left,right in zip(intervals,intervals[1:]):ge(right[0],left[1],'Dock service nonoverlap')
    if set(completions)!=set(parents): raise InfeasiblePlan('Parent completion coverage')
    for pid,c in completions.items():eq(result['parent_completion_seconds'][pid],c,'Parent maximum completion')
    overtime=sum(max(0,(completions[pid]-number(p['deadline_seconds']))/3600) for pid,p in parents.items())
    objective=number(d['lambda'])*overtime+distance/len(fleet)
    eq(result['objective_value'],objective,'Full parent-level objective')
    return {'passed':True,'complete_for_selected_tex':True,'lots_checked':len(lots),'parents_checked':len(parents),'vehicles_checked':len(fleet),'service_intervals_checked':sum(map(len,calendars.values())),'maximum_load':max_load,'recomputed_objective':objective}
