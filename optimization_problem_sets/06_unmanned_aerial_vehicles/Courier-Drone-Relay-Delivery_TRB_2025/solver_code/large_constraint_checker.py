
"""Exact sparse-candidate M1 row check, with algebraic proof for inactive arc rows."""
import math, re

def check(data,result,tolerance=1e-5):
    sol=result['solution']
    if sol['all_unlisted_original_variables'] != 0:
        raise ValueError('Explicit zero default for every unlisted variable is required')
    values=sol['nonzero_original_variables']
    O,R,D=data['orders'],data['couriers'],data['drones']; Rs,Ds=set(R),set(D)
    AP=[a for o in O for a in data['pickup_tasks'][o]]; AL=[a for o in O for a in data['delivery_tasks'][o]]
    A=AP+AL; As=set(A); F={(a,b) for o in O for a in data['pickup_tasks'][o] for b in data['delivery_tasks'][o]}
    H=max(data['latest_departure'].values()); w=data['task_time']; l=data['latest_departure']
    families={k:{} for k in ('beta','tauC','tauD','endC','gammaC','gammaD')}
    for name,value in values.items():
        match=re.fullmatch(r'(beta|tauC|tauD|endC|gammaC|gammaD)\[([^\[\]]+)\]',name)
        if not match or isinstance(value,bool) or not math.isfinite(float(value)):
            raise ValueError('Unknown or nonfinite candidate variable: '+name)
        family=match[1]; ids=tuple(match[2].split(',')); value=float(value)
        if family in ('beta','tauC','tauD'):
            valid=len(ids)==1 and ids[0] in As
        elif family=='endC': valid=len(ids)==1 and ids[0] in Rs
        elif family=='gammaC':
            valid=len(ids)==3 and ids[0] in Rs and ids[1] in As|{'__start'} and ids[2] in As|{'__end'} and ids[1]!=ids[2]
        else: valid=len(ids)==3 and ids[0] in Ds and ids[1:] in F
        if not valid or value < 0:
            raise ValueError('Variable index/domain violation: '+name)
        if family in ('beta','gammaC','gammaD') and value not in (0.,1.):
            raise ValueError('Constructive policy must contain exact binary decisions')
        families[family][ids]=value
    def val(k,*idx):return families[k].get(tuple(idx),0.)
    peak={}
    def test(label,amount):
        amount=float(amount)
        if not math.isfinite(amount):raise ValueError('Nonfinite model residual '+label)
        peak[label]=max(peak.get(label,0.),amount,0.)
        if amount>tolerance:raise ValueError(label+' violation '+str(amount))
    for a in A:
        test('tauC_deadline',val('tauC',a)-l[a]*val('beta',a)); test('tauD_H',val('tauD',a)-H)
        if a in AP:test('pickup_sync',val('tauC',a)+w[a]*val('beta',a)-val('tauD',a))
        else:test('delivery_sync',val('tauD',a)-val('tauC',a))
    revenue=0.
    for o in O:
        bp=sum(val('beta',a) for a in data['pickup_tasks'][o]); bl=sum(val('beta',a) for a in data['delivery_tasks'][o])
        test('order_at_most_one',bp-1); test('order_pickup_delivery',abs(bp-bl)); revenue+=data['value'][o]*bp
    activeD={}; drone_cost=0.
    for (d,a,b),v in families['gammaD'].items():
        if v:activeD.setdefault(d,[]).append((a,b))
    countF={key:0 for key in F}
    for d in D:
        pairs=activeD.get(d,[]); test('drone_one_order',len(pairs)-1); cfg=data['drone'][d]
        travel=0.; pickups={}
        for a,b in pairs:
            countF[a,b]+=1;pickups[a]=pickups.get(a,0)+1
            travel+=cfg['reposition'][a]+data['flight'][a][b]
        for a,number in pickups.items():test('drone_release',(cfg['release']+cfg['reposition'][a])*number-val('tauD',a))
        test('drone_budget',travel-cfg['travel_budget']);test('drone_travel_domain',-travel);drone_cost+=cfg['cost']*travel
    for a,b in F:
        active=countF[a,b];test('drone_assignment',val('beta',a)+val('beta',b)-1-active)
        test('flight_time',val('tauD',a)+data['flight'][a][b]-(H+data['flight'][a][b])*(1-active)-val('tauD',b))
    activeC={}
    for (r,a,b),v in families['gammaC'].items():
        if v:activeC.setdefault(r,[]).append((a,b))
    owners={a:0 for a in A};courier_cost=0.; active_rows=0
    for r in R:
        cfg=data['courier'][r]; edges=activeC.get(r,[]);out={};inc={};travel=0.
        for a,b in edges:
            out[a]=out.get(a,0)+1;inc[b]=inc.get(b,0)+1
            h=cfg['empty_time'][a][b];travel+=w.get(a,0)+h;active_rows+=1
            if a=='__start':
                if b!='__end':test('courier_release',cfg['release']+h-val('tauC',b))
            else:
                target=val('endC',r) if b=='__end' else val('tauC',b)
                test('courier_time',val('tauC',a)+w[a]+h-target)
        test('depot_departure',abs(out.get('__start',0)-1));test('depot_return',abs(inc.get('__end',0)-1))
        for a in A:
            test('task_flow',abs(out.get(a,0)-inc.get(a,0)));test('task_degree',out.get(a,0)-1);owners[a]+=out.get(a,0)
        test('courier_budget',travel-cfg['travel_budget']);test('courier_travel_domain',-travel);courier_cost+=cfg['cost']*travel
    for a in A:test('task_assignment',abs(owners[a]-val('beta',a)))
    objective=revenue-courier_cost-drone_cost
    test('objective',abs(objective-float(result['objective_value'])))
    return {'passed':True,'complete_for_current_tex':True,'certificate_type':'all_active_rows_and_inactive_row_identity',
            'row_family_max_violations':peak,'active_courier_rows':active_rows,'objective_recomputed':objective,
            'inactive_courier_time_proof':'For every unselected real-task arc, tauC[a]+w[a]+h-(l[a]+w[a]+h)=tauC[a]-l[a]<=0; every target tauC/endC>=0. Both conditions checked for all tasks/endpoints.',
            'inactive_release_proof':'For each unselected start arc release+h-(release+h)=0; all target times>=0. Drone unused-pickup release RHS=0.',
            'all_binary_domains_checked':True,'all_missing_variables':'Zero is explicit, index schema excludes unknown variables; every mandatory depot flow is checked, missing required decisions fail.',
            'optimality_claim':False}
