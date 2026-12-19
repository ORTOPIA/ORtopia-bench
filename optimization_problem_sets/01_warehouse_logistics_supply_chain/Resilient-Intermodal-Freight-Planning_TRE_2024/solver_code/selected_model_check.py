"""Full selected two-stage model certificate, with explicit sparse-zero lifting."""
import math
from collections import defaultdict


def check_solution(data, result, checkpoint=lambda:None, tolerance=1e-6):
    d=data['completed_model'];E,K,S,N=d['arcs'],d['orders'],d['scenarios'],d['nodes']
    def num(x):
        if isinstance(x,bool) or not isinstance(x,(int,float)) or not math.isfinite(x):raise ValueError('Missing/nonfinite numeric certificate')
        return float(x)
    def ge(a,b,label):
        if num(a)<num(b)-tolerance:raise ValueError(label)
    def eq(a,b,label):
        if abs(num(a)-num(b))>tolerance*max(1,abs(a),abs(b)):raise ValueError(label)
    def integer(x,label):
        ge(x,0,label)
        if abs(num(x)-round(x))>tolerance:raise ValueError(label)
    def vector(value,n,label):
        if not isinstance(value,list) or len(value)!=n:raise ValueError(label+' dimension')
        return [num(x) for x in value]
    def selected(options,label):
        answer=set()
        for key,option in options.items():
            e=int(key)
            if e in answer or not 0<=e<len(E) or str(e)!=str(key):raise ValueError(label+' index')
            # Existing files encode selected option index0, rather than binary0.
            eq(option,0,label+' sole option index');answer.add(e)
        return answer
    fleet=vector(result['fleet'],len(E),'fleet')
    for x in fleet:integer(x,'First-stage integer fleet')
    beta=selected(result['preparedness'],'Preparation')
    first=20000*len(beta)+sum((a['fixed_cost']+a['road_vehicle_externality']*a['distance'])*fleet[e] for e,a in enumerate(E))
    eq(result['first_stage_cost'],first,'First-stage cost')
    plans=result['scenario_solutions']
    if len(plans)!=len(S) or sorted(p['scenario'] for p in plans)!=list(range(len(S))):raise ValueError('Scenario coverage')
    complete=[];total=first
    modes=set(a['mode'] for a in E)
    for plan in plans:
        checkpoint();s=plan['scenario'];sc=S[s];gamma=selected(plan['recovery'],'Recovery')
        if s==0 and gamma:raise ValueError('No normal-scenario recovery')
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
        ge(d['budget'],budget,'Scenario action budget');eq(plan['budget_used'],budget,'Reported budget');recourse+=5000*len(gamma)
        eq(plan['probability'],sc['probability'],'Scenario probability');eq(plan['objective_recourse'],recourse,'Full scenario cost');total+=sc['probability']*recourse
        complete.append({'scenario':s,'binary_recovery':[int(e in gamma) for e in range(len(E))],'order_vehicle_counts':[[yk[k,e] for e in range(len(E))] for k in range(len(K))],'binary_used_arcs':[[z[k,e] for e in range(len(E))] for k in range(len(K))]})
    eq(result['objective'],total,'Full expected objective')
    return {'passed':True,'complete_for_selected_tex':True,'all_scenarios_checked':len(S),'arcs_checked':len(E),'orders_checked':len(K),'nodes_checked':len(N),'recomputed_objective':total,'certificate_lifting':{'zero_omitted_flows_and_transfers':True,'binary_preparation':[int(e in beta) for e in range(len(E))],'scenario_auxiliary_variables':complete}}
