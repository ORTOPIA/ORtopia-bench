import math,itertools,collections

def check_solution(d,result,tol=1e-5):
    errors=[]
    def check(condition,label):
        if not condition and len(errors)<30:errors.append(label)
    try:
        V=d['nodes'];cap={v:d['capacity'][str(v)] for v in V};initial={v:d['initial'][str(v)] for v in V};q=dict(initial)
        positions={};n=0
        for v in V:
            for _ in range(initial[v]):positions[n]=v;n+=1
        tasks={t['id']:t for t in d['tasks']};seen=[];empty=collections.Counter();clock=0.;empty_dist=0.;total=0.
        for leg in result['schedule']:
            a,b,k=leg['origin'],leg['destination'],leg['drone'];task=leg['task_id'];distance=float(d['distance_km'][str(a)][str(b)])
            check(a in V and b in V and k in positions,'flight domain')
            check(positions[k]==a and q[a]>=1 and q[b]<cap[b],'drone continuity and parking')
            if task is None:
                check(a!=b,'empty flight domain');release=0;loading=0;empty[a,b]+=1;empty_dist+=distance
            else:
                t=tasks[task];seen.append(task);check(a==t['origin'] and b==t['destination'],'labelled task OD')
                release=t.get('ready_time',0);loading=d['loading_unloading_seconds']
            ready=max(clock,release);dep=ready+loading;arr=dep+1000*distance/d['speed_mps'];end=arr+loading
            for key,expected in [('start_loading',ready),('departure',dep),('arrival',arr),('service_end',end),('distance_km',distance)]:
                value=float(leg[key]);check(math.isfinite(value) and abs(value-expected)<=tol,key)
            clock=end;positions[k]=b;q[a]-=1;q[b]+=1;total+=distance
            check(all(0<=q[v]<=cap[v] for v in V),'all parking domains')
        check(collections.Counter(seen)==collections.Counter(tasks.keys()),'each labelled task exactly once')
        cuts=0
        for v in V:
            df=sum(t['origin']==v for t in tasks.values())-sum(t['destination']==v for t in tasks.values())
            degree=df+sum(((i==v)-(j==v))*value for (i,j),value in empty.items())
            check(initial[v]-cap[v]<=degree<=initial[v] and q[v]==initial[v]-degree,'degree and final parking')
        inactive=[v for v in V if initial[v]==0]
        for size in range(1,len(inactive)+1):
            for subset in itertools.combinations(inactive,size):
                W=set(subset)
                if not any((t['origin'] in W)!=(t['destination'] in W) for t in tasks.values()) and any(t['origin'] in W or t['destination'] in W for t in tasks.values()):
                    cuts+=1;check(sum(n for (i,j),n in empty.items() if (i in W)!=(j in W))>=1,'every inactive subset connectivity cut')
        check(math.isfinite(float(result['objective_value'])) and abs(empty_dist-result['objective_value'])<=tol,'objective')
        check(abs(total-result['total_distance_km'])<=tol,'total distance')
        return {'passed':not errors,'all_tex_groups_checked':True,'issues':errors,'labelled_tasks_checked':len(seen),'serial_legs_checked':len(result['schedule']),
                'inactive_subset_cuts_checked':cuts,'empty_distance_recomputed':empty_dist,'total_distance_recomputed':total,'tolerance':tol}
    except (KeyError,ValueError,TypeError,IndexError,OverflowError,ZeroDivisionError) as exc:
        return {'passed':False,'all_tex_groups_checked':False,'issues':errors+[str(exc)]}
