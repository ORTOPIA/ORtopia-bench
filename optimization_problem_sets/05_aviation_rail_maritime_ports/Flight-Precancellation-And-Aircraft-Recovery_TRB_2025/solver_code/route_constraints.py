"""Complete selected route physical and two-stage master verification."""
import math,collections
def check_solution(data,result):
    errors=[];tol=1e-6;flights=set(data['flights']);advance=result['advance_cancellations'];obj=sum(data['advance_cancel_cost'][f] for f in advance)
    def check(ok,label):
        if not ok:errors.append(label)
    check(len(advance)==len(set(advance)) and set(advance)<=flights,'first-stage cancellation domain')
    check(set(result['recovery'])==set(data['scenarios']),'all scenarios and shared first stage')
    for sid,sc in data['scenarios'].items():
        r=result['recovery'][sid];late=r['late_cancellations'];coverage=collections.Counter(advance+late);slots=collections.Counter();bases=collections.Counter();cost=0.;cpmap={cp['id']:cp for cp in sc['flight_copies']}
        check(len(cpmap)==len(sc['flight_copies']),'unique flight copy identifiers')
        check(len(late)==len(set(late)) and set(late)<=flights,'scenario cancellation domain')
        check(set(r['routes'])==set(data['aircraft']),'all aircraft route decisions')
        for a,rs in r['routes'].items():
            check(len(rs)<=1,'3 at most one route per aircraft')
            for route in rs:
                state=sc.get('aircraft_availability',{}).get(a,data['aircraft'][a]);airport=state['airport'];ready=state['ready_time'];used=[];rc=0.;rslt=collections.Counter()
                check(ready<=sc['horizon']+tol,'initial aircraft availability/horizon')
                for cid in route['copies']:
                    cp=cpmap[cid];check(a in cp['compatible_aircraft'],'aircraft compatibility');check(cp['origin']==airport and cp['departure']>=ready-tol,'connected airport and turn/availability');check(cp['arrival']>cp['departure'] and cp['arrival']<=sc['horizon']+tol,'flight timing and horizon')
                    used.append(cp['flight']);rc+=cp['swap_cost'][a]+cp['delay_cost'];airport=cp['destination'];ready=cp['arrival']+cp.get('turnaround',data['aircraft'][a]['turnaround']);rslt.update(cp['slot_use'])
                check(len(used)==len(set(used)),'at most one copy of flight per route');check(set(route['flights'])==set(used),'flight incidence coefficients');check(route['end_base']==airport,'end-base coefficient');check(collections.Counter(route['slots'])==rslt,'slot-use coefficients');check(math.isfinite(route['cost']) and abs(route['cost']-rc)<=tol,'route cost coefficient')
                coverage.update(used);slots.update(rslt);bases.update([airport]);cost+=rc
        check(coverage==collections.Counter(flights),'2 exact flight coverage/cancellation')
        check(all(slots[o]<=cap+tol for o,cap in sc['slot_capacity'].items()) and set(slots)<=set(sc['slot_capacity']),'4 all airport slot capacities')
        for b,target in data['base_requirement'].items():
            slack=r['base_shortage'][b];check(math.isfinite(slack) and slack>=-tol and abs(slack-round(slack))<=tol,'shortage nonnegative integer domain');check(bases[b]+slack>=target-tol,'5 base shortage requirement');cost+=data['base_penalty'][b]*slack
        cost+=sum(sc['cancel_cost'][f] for f in late);obj+=sc['probability']*cost
    check(math.isfinite(result['objective_value']) and abs(obj-result['objective_value'])<=tol,'1 expected cost objective')
    return {'passed':not errors,'errors':errors[:40],'objective_recomputed':obj,'scope':'complete selected physical route domain and all two-stage master constraints'}
