"""Full selected two-stage model certificate, with explicit sparse-zero lifting."""
import math
from collections import defaultdict


class ConstraintViolation(ValueError):
    """A numerical violation after decoding the decision variables."""


def check_solution(data, result, checkpoint=lambda:None, tolerance=1e-6):
    d=data['completed_model'];E,K,S,N=d['arcs'],d['orders'],d['scenarios'],d['nodes']
    def num(x):
        if isinstance(x,bool) or not isinstance(x,(int,float)) or not math.isfinite(x):raise ValueError('Missing/nonfinite numeric certificate')
        return float(x)
    def ge(a,b,label):
        if num(a)<num(b)-tolerance:raise ConstraintViolation(f'{label}: {a} < {b}')
    def eq(a,b,label):
        if abs(num(a)-num(b))>tolerance*max(1,abs(a),abs(b)):raise ConstraintViolation(f'{label}: {a} != {b}')
    def integer(x,label):
        ge(x,0,label)
        if abs(num(x)-round(x))>tolerance:raise ConstraintViolation(f'{label}: nonintegral {x}')
    def vector(value,n,label):
        if not isinstance(value,list) or len(value)!=n:raise ValueError(label+' dimension')
        return [num(x) for x in value]
    def selected(options,label):
        answer=set()
        for key,option in options.items():
            e=int(key)
            if e in answer or not 0<=e<len(E) or str(e)!=str(key):raise ValueError(label+' index')
            # Existing files encode selected option index0, rather than binary0.
            if abs(num(option))>tolerance*max(1,abs(option)):raise ValueError(label+' sole option index')
            answer.add(e)
        return answer
    fleet=vector(result['fleet'],len(E),'fleet')
    for x in fleet:integer(x,'First-stage integer fleet')
    plans=result['scenario_solutions']
    dense=any('gamma' in plan for plan in plans)
    if dense:
        # Dense binary arc flags are distinct from the archived sparse map
        # of selected option indices. Require an explicit gamma and every arc.
        def flags(values):
            if set(values)!={str(i) for i in range(len(E))} or any(num(x) not in (0,1) for x in values.values()):
                raise ValueError('Incomplete binary arc flags')
            return {int(i) for i,x in values.items() if x}
        def matrix(rows,n,label):
            if type(rows) is not list or len(rows)!=len(K):
                raise ValueError(label+' row count')
            return [vector(row,n,label) for row in rows]
        # The dense notation must be unambiguous. All-zero preparation
        # codes also admit a sparse reading when the full set is affordable.
        beta=flags(result['preparedness'])
        if 'beta' in result:
            if flags(result['beta'])!=beta:raise ValueError('Conflicting preparation flags')
        elif not beta and 20000*len(E)<=d['budget']:
            raise ValueError('Ambiguous preparation codes: include explicit binary beta flags')
        decoded=[]
        for plan in plans:
            item=dict(plan)
            for key,alias in [('recovery','gamma'),('flows','X'),('unmet','U'),('vehicles','Y_prime'),
                              ('order_vehicles','Y_k'),('used','Z'),('transfers','n'),('arrival','A'),('lateness','DL')]:
                if key in item and alias in item and item[key]!=item[alias]:
                    raise ValueError('Conflicting duplicate decision: '+key)
            if 'gamma' not in item or 'X' not in item or 'Z' not in item:
                raise ValueError('Mixed binary and sparse recovery encodings')
            for new,old in [('lost','unmet'),('arrival_times','arrival'),('delays','lateness'),('objective_recourse','cost')]:
                if new in item and old in item and item[new]!=item[old]:
                    raise ValueError('Conflicting field: '+new)
                if old in item:item[new]=item[old]
            item['recovery']={str(e):0 for e in flags(item['gamma'])}
            flow=matrix(item['flows'],len(E),'flow')
            transfer=matrix(item['transfers'],len(N),'transfer')
            item['used']=matrix(item['used'],len(E),'usage')
            item['order_vehicles']=matrix(item['order_vehicles'],len(E),'vehicles per order')
            item['flows']=[dict(order=k,arc=e,quantity=x) for k,row in enumerate(flow) for e,x in enumerate(row) if x]
            item['transfers']=[dict(order=k,node=N[i],quantity=x) for k,row in enumerate(transfer) for i,x in enumerate(row) if x]
            decoded.append(item)
        plans=decoded
    else:
        beta=selected(result['preparedness'],'Preparation')
    first=20000*len(beta)+sum((a['fixed_cost']+a['road_vehicle_externality']*a['distance'])*fleet[e] for e,a in enumerate(E))
    # Costs and budget totals are observations, not decisions. Recompute
    # every scenario before judging any of the submitted aggregate claims.
    claims = []
    def reported(record, key, actual, label):
        try:
            eq(record.get(key), actual, label)
        except ValueError:
            claims.append(dict(field=key, label=label, expected=actual,
                               submitted=record.get(key) if type(record.get(key)) in (int, float) else None))
    reported(result,'first_stage_cost',first,'First-stage cost')
    if len(plans)!=len(S) or sorted(p['scenario'] for p in plans)!=list(range(len(S))):raise ValueError('Scenario coverage')
    complete=[];total=first
    modes=set(a['mode'] for a in E)
    for plan in plans:
        checkpoint();s=plan['scenario'];sc=S[s];gamma=selected(plan['recovery'],'Recovery')
        if s==0 and gamma:raise ConstraintViolation('No normal-scenario recovery')
        lost=vector(plan['lost'],len(K),'Lost');arr=vector(plan['arrival_times'],len(K),'Arrival');delay=vector(plan['delays'],len(K),'Delay');yp=vector(plan['vehicles'],len(E),'Scenario vehicles');con=vector(plan['consolidation'],len(E),'Consolidation')
        x={};transfer={}
        for row in plan['flows']:
            k,e=row['order'],row['arc'];v=num(row['quantity'])
            if not isinstance(k,int) or not isinstance(e,int) or not 0<=k<len(K) or not 0<=e<len(E) or (k,e) in x:raise ValueError('Flow index/duplicate')
            ge(v,0,'Flow domain');x[k,e]=v
        for row in plan['transfers']:
            k,node=row['order'],row['node'];v=num(row['quantity'])
            if not isinstance(k,int) or not 0<=k<len(K) or node not in N or node==K[k]['destination'] or (k,node) in transfer:raise ValueError('Transfer index/duplicate')
            integer(v,'Transfer nonnegative integer');transfer[k,node]=v
        yk={};z={};recourse=0.
        for e,a in enumerate(E):
            checkpoint();integer(yp[e],'Scenario vehicle domain');integer(con[e],'Consolidation domain');ge(fleet[e],yp[e],'Nonanticipative fleet cover')
            flow=sum(x.get((k,e),0) for k in range(len(K)))
            cap=(1-sc['reduction'].get(str(e),0))*a['capacity']+.2*a['capacity']*(e in beta)+.5*a['capacity']*(e in gamma)
            ge(cap,flow,'Scenario physical capacity');ge(a['vehicle_capacity']*yp[e],flow,'Aggregate vehicle capacity')
            for k,q in enumerate(K):
                flow_k=x.get((k,e),0);z[k,e]=int(flow_k>0);yk[k,e]=int(math.ceil(flow_k/a['vehicle_capacity']))
                if dense:
                    z[k,e]=plan['used'][k][e]
                    if z[k,e] not in (0,1):raise ConstraintViolation('Binary arc use')
                    yk[k,e]=plan['order_vehicles'][k][e]
                integer(yk[k,e],'Order-vehicle domain');ge(a['vehicle_capacity']*yk[k,e],flow_k,'Order vehicle capacity');ge(flow_k,z[k,e],'Z lower linkage');ge(q['quantity']*z[k,e],flow_k,'Z upper linkage')
                recourse+=(a['variable_cost']+a['distance']*(d['carbon_price']*a['emission']+a['social_per_unit']))*flow_k
            eq(con[e],sum(yk[k,e] for k in range(len(K)))-yp[e],'Consolidation equality')
            recourse+=(a['consolidation_cost']+d['carbon_price']*a['consolidation_emission'])*con[e]
        for k,q in enumerate(K):
            checkpoint();ge(lost[k],0,'Lost lower');ge(q['quantity'],lost[k],'Lost upper');ge(arr[k],0,'Arrival domain');ge(delay[k],0,'Delay domain')
            incoming=defaultdict(float);outgoing=defaultdict(float)
            travel=2*len(gamma)
            for e,a in enumerate(E):
                value=x.get((k,e),0);incoming[a['destination'],a['mode']]+=value;outgoing[a['origin'],a['mode']]+=value
                nominal=a['time']*(1+sc['delay'].get(str(e),0));recovered=a['time']*(1+.3*sc['delay'].get(str(e),0))
                travel+=z[k,e]*(nominal+(recovered-nominal)*(e in gamma))
            for node in N:
                balance=sum(outgoing[node,mode]-incoming[node,mode] for mode in modes)
                expected=q['quantity']-lost[k] if node==q['origin'] else -q['quantity']+lost[k] if node==q['destination'] else 0
                eq(balance,expected,'Every-node flow conservation')
                if node!=q['destination']:
                    nt=transfer.get((k,node),0);integer(nt,'Transfer domain')
                    for mode in modes:ge(nt,incoming[node,mode]-outgoing[node,mode],'Every-mode transfer bound')
                    travel+=d['transfer_time']*nt;recourse+=(d['transfer_cost']+d['carbon_price']*d['transfer_emission'])*nt
            ge(arr[k],travel,'Arrival certificate including all recovery implementation times');ge(delay[k],arr[k]-q['due'],'Physical lateness')
            recourse+=d['lost_cost']*lost[k]+d['delay_cost']*delay[k]
        budget=20000*len(beta)+5000*len(gamma)-1000*len(beta&gamma)
        ge(d['budget'],budget,'Scenario action budget')
        if 'budget_used' in plan or not dense:reported(plan,'budget_used',budget,f'Scenario {s} budget')
        recourse+=5000*len(gamma)
        reported(plan,'probability',sc['probability'],f'Scenario {s} probability');reported(plan,'objective_recourse',recourse,f'Scenario {s} cost');total+=sc['probability']*recourse
        complete.append({'scenario':s,'binary_recovery':[int(e in gamma) for e in range(len(E))],'order_vehicle_counts':[[yk[k,e] for e in range(len(E))] for k in range(len(K))],'binary_used_arcs':[[z[k,e] for e in range(len(E))] for k in range(len(K))]})
    reported(result,'objective',total,'Full expected objective')
    if 'objective_value' in result:
        reported(result,'objective_value',total,'Submitted objective value')
    if claims:
        return dict(passed=False, feasibility_passed=True, claim_verified=False, objective_verified=False,
                    reason='Inconsistent or missing reports: '+', '.join(c['label'] for c in claims[:8]),
                    check_completed=True, recomputed_objective=total, recomputed_first_stage_cost=first,
                    all_scenarios_checked=len(S), mismatches=claims)
    return {'passed':True,'complete_for_selected_tex':True,'all_scenarios_checked':len(S),'arcs_checked':len(E),'orders_checked':len(K),'nodes_checked':len(N),'recomputed_objective':total,'certificate_lifting':{'zero_omitted_flows_and_transfers':True,'binary_preparation':[int(e in beta) for e in range(len(E))],'scenario_auxiliary_variables':complete}}
