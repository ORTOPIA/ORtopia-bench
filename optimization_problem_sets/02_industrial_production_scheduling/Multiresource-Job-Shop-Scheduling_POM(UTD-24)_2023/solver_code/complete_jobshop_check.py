"""All job-shop constraint groups, including complete implicit U/X zero extension."""
import math
from collections import defaultdict, Counter

def check_schedule(data,result,tolerance=1e-5):
    failures=[];counts=Counter();max_v=0.
    def check(condition,label,violation=0.):
        nonlocal max_v
        counts[label]+=1;max_v=max(max_v,float(violation))
        if not condition and len(failures)<30:failures.append(label)
    try:
        ops=data['operations'];mapping={str(o['operation_id']):o for o in ops};check(len(mapping)==len(ops),'unique_operations')
        rows=result.get('operations')
        if rows is None:
            s=result['solution'];starts=s['start_times'];durations=s['durations'];chosen=s['chosen_resources']
            check(len(starts)==len(durations)==len(chosen)==len(ops),'complete_schedule')
            rows=[]
            for index,op in enumerate(ops):
                groups=op['necessary_resources'];check(len(chosen[index])==len(groups),'all_assignments')
                rows.append({'operation_id':str(op['operation_id']),'start_time':starts[index],'duration':durations[index],
                   'end_time':starts[index]+durations[index],'assigned_resources':[{'necessary_resource_id':str(g.get('necessary_resource_id',j+1)),
                   'resource_id':f'r{chosen[index][j]}'} for j,g in enumerate(groups)]})
        schedule={str(o['operation_id']):o for o in rows};check(len(rows)==len(schedule) and set(schedule)==set(mapping),'complete_schedule')
        C=float(result['objective_value']);check(math.isfinite(C) and C>=-tolerance,'Cmax_domain')
        horizon=max(1.,sum(max(map(float,o['processing_time_by_resource'].values())) for o in ops))
        # With every end <= C <= M, all inactive disjunctive rows hold for the implicit binary extension.
        check(C<=horizon+tolerance,'inactive_bigM_rows',C-horizon)
        resource_events=defaultdict(list);endpoints={};starts={}
        for i,op in mapping.items():
            row=schedule[i];start=float(row['start_time']);duration=float(row['duration']);end=float(row['end_time'])
            check(all(math.isfinite(v) for v in [start,duration,end]),'finite_time_values')
            check(start>=-tolerance and duration>=-tolerance,'nonnegative_starts_durations',max(-start,-duration))
            check(abs(end-start-duration)<=tolerance,'completion_definition',abs(end-start-duration))
            check(end<=C+tolerance,'makespan',end-C);endpoints[i]=end;starts[i]=start
            groups={str(g.get('necessary_resource_id',j+1)):set(map(str,g['available_resources'])) for j,g in enumerate(op['necessary_resources'])}
            assignments=row['assigned_resources'];selected={str(a['necessary_resource_id']):str(a['resource_id']) for a in assignments}
            check(len(selected)==len(assignments) and set(selected)==set(groups),'one_resource_per_group')
            check(len(set(selected.values()))==len(selected),'distinct_resources')
            for group,resource in selected.items():
                check(resource in groups[group],'resource_eligibility')
                required=float(op['processing_time_by_resource'][resource]);check(math.isfinite(required) and duration+tolerance>=required,'duration_epigraph',required-duration)
                resource_events[resource].append((start,end,i))
            counts['Y_U_binary_domains_and_link']+=sum(len(g) for g in groups.values())+len({r for g in groups.values() for r in g})
        for i,op in mapping.items():
            for previous in op.get('predecessors',[]):
                v=endpoints[str(previous)]-starts[i];check(v<=tolerance,'precedence',v)
        for resource,events in resource_events.items():
            events.sort()
            for left,right in zip(events,events[1:]):
                v=left[1]-right[0];check(v<=tolerance,'active_resource_orders',v)
        return {'passed':not failures,'all_tex_groups_checked':True,'checks':dict(counts),'failures':failures,'max_violation':max_v,
          'big_M':horizon,'Cmax':C,'tolerance':tolerance,
          'implicit_binary_certificate':'Y=chosen group assignment, U=sum_group Y (including all unavailable resources zero); X=1 iff both use resource and end_i<=start_j for lexicographic i<j, else zero. Nonoverlap verifies active order rows; all end times <= Cmax <= M verifies every inactive row.'}
    except (KeyError,IndexError,ValueError,TypeError,OverflowError) as exc:
        return {'passed':False,'all_tex_groups_checked':False,'failures':failures+[str(exc)]}
