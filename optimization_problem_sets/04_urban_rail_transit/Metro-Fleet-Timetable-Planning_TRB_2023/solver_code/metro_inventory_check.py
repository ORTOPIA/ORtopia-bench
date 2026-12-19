"""Enumerate the paper's minute-by-minute metro arcs in the published coordinate order."""
import math
import numpy as np


def line_arcs(data,line):
    raw=data['original_input'];H=data['network_end_minute'];end=sum(raw['time_period_duration'].values())
    move=raw['line_travel_time'][line];dead=data['depot_access_minutes'][line];turn=data['turnaround_minutes']
    for t in range(H+1):
        if t<H:
            for station in (0,1,2,3):yield ('wait',station,station,t,t+1,-1)
        if t<end and t+move<=H:
            yield ('service',0,1,t,t+move,0);yield ('service',2,3,t,t+move,1)
        if t+turn<=H:
            yield ('turn',1,2,t,t+turn,-1);yield ('turn',3,0,t,t+turn,-1)
        if t<end and t+dead<=H:
            yield ('pull_out',4,0,t,t+dead,0);yield ('pull_out',5,2,t,t+dead,1)
        if t+dead<=H:
            yield ('pull_in',3,4,t,t+dead,0);yield ('pull_in',1,5,t,t+dead,1)


def check_canonical(data,candidate,tolerance=1e-5):
    raw=data['original_input'];H=data['network_end_minute'];K=raw['K'];D=raw['D'];intervals=np.cumsum([raw['time_period_duration'][k] for k in K])
    values=candidate.get('decision_values')
    if not isinstance(values,dict):return None
    def numeric(key):
        val=values[key]
        if not isinstance(val,(int,float,np.floating,np.integer)) or isinstance(val,bool) or not math.isfinite(val):raise ValueError('Nonfinite metro decision '+key)
        return val
    try:
        worst=0.;count=0;arc_id=0;rows=3;totals=dict.fromkeys(D,0.);dev=0.;zs={d:numeric('z['+d+']') for d in D}
        for d,z in zs.items():worst=max(worst,-z,z-raw['c_d'][d],abs(z-round(z)))
        worst=max(worst,sum(zs.values())-sum(raw['c_d'].values()));count+=len(D)
        for line in raw['L']:
            capacity=np.array([numeric(f'r[{d},{line}]') for d in D]);count+=2
            for j,d in enumerate(D):
                totals[d]+=capacity[j];worst=max(worst,-capacity[j],abs(capacity[j]-round(capacity[j])))
            station=np.zeros((4,H+1));stock=np.zeros((2,H+1));depts=np.zeros((2,H+1));arrs=np.zeros((2,H+1))
            for kind,u,v,begin,end,tag in line_arcs(data,line):
                use=numeric(f'x[{arc_id}]');arc_id+=1
                worst=max(worst,-use,use-1,abs(use-round(use)))
                if u<4:station[u,begin]+=use
                else:stock[tag,begin]-=use
                if v<4:station[v,end]-=use
                else:stock[tag,end]+=use
                if kind=='service':depts[tag,begin]+=use;arrs[tag,end]+=use
            inventory=capacity[:,None]+stock.cumsum(axis=1)
            worst=max(worst,np.max(abs(station)),np.max(-inventory),np.max(abs(inventory[:,-1]-capacity)))
            head=math.ceil(raw['min_headway'][line]/60)
            for tag in (0,1):
                for events in [depts,arrs]:
                    prefix=np.r_[0.,np.cumsum(events[tag])]
                    totals_window=prefix[np.minimum(H+1,np.arange(H+1)+head)]-prefix[:-1]
                    worst=max(worst,totals_window.max()-1)
                start=0
                for k,end in zip(K,intervals):
                    f=depts[tag,start:end].sum();phi=numeric(f'phi[{tag},{line},{k}]');dev+=phi;count+=1
                    worst=max(worst,-phi,abs(raw['expected_frequency'][line][k]-f)-phi);start=end
            rows+=10*(H+1)+4*len(K)
        count+=arc_id
        if len(values)!=count:return dict(passed=False,reason='Missing or extraneous metro decisions')
        for d in D:worst=max(worst,totals[d]-zs[d])
        obj=data['omega_cost']*raw['vehicle_cost_per_unit']*sum(zs.values())+data['omega_deviation']*dev
        if candidate.get('objective_value') is not None:
            reported=candidate['objective_value']
            if type(reported) not in (int,float) or not math.isfinite(reported):raise ValueError('Nonfinite objective')
            worst=max(worst,abs(obj-reported))
        return dict(passed=bool(worst<=tolerance),max_violation=float(worst),objective_recomputed=float(obj),variables_checked=count,constraints_checked=rows)
    except (KeyError,TypeError,ValueError,IndexError) as exc:
        return dict(passed=False,reason=str(exc))


def registered_coordinates(data):
    raw=data['original_input'];h=data['network_end_minute'];end=sum(raw['time_period_duration'].values());count=0
    for line in raw['L']:
        move=raw['line_travel_time'][line];dead=data['depot_access_minutes'][line];turn=data['turnaround_minutes']
        count+=4*h+2*max(0,min(end,h-move+1))+2*max(0,h-turn+1)+2*max(0,min(end,h-dead+1))+2*max(0,h-dead+1)
    for i in range(count):yield f'x[{i}]'
    for depot in raw['D']:yield f'z[{depot}]'
    for depot in raw['D']:
        for line in raw['L']:yield f'r[{depot},{line}]'
    for direction in (0,1):
        for line in raw['L']:
            for period in raw['K']:yield f'phi[{direction},{line},{period}]'


def check_submission(data,candidate,ctx):
    from field_alignment import align_variable_values
    source=next((name for name in ('decision_values','primal_values','variable_values','variables') if name in candidate),'decision_values')
    values=candidate.get(source)
    if not isinstance(values,dict) or ctx['name_map'].get('variables') or not all(k in values for k in registered_coordinates(data)):
        names=list(registered_coordinates(data));aligned=align_variable_values(ctx,names,values,source)
        values=aligned if isinstance(aligned,dict) else dict(zip(names,aligned,strict=True))
    result=check_canonical(data,dict(candidate,decision_values=values))
    if result['passed'] and ctx['export_values']:ctx['exported_values']=values
    return result
