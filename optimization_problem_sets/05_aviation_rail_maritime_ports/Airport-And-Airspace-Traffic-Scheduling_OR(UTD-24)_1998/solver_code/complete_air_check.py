"""Full TFMP feasibility from the lossless monotone binary event representation."""
import math
from collections import defaultdict, Counter
import numpy as np

def check_events(data, events, objective, tolerance=1e-5):
    failures=[];counts=Counter();worst=0.0
    def check(ok,label):
        counts[label]+=1
        if not ok and len(failures)<30:failures.append(label)
    try:
        flights=list(data['mathcal_F']);airports=list(data['mathcal_K']);sectors=list(data['mathcal_J'])
        times=data['mathcal_T'];h=len(times)
        check(h>0 and all(t==i for i,t in enumerate(times,1)),'time_grid')
        check(set(events)==set(flights),'all_flight_events')
        departure=defaultdict(Counter);arrival=defaultdict(Counter);occupancy=defaultdict(Counter)
        obj=0.;normalized={}
        for f in flights:
            path=data['P_f'][f];event=events[f]
            check(set(event)==set(path),'all_path_events');normalized[f]={}
            for j in path:
                value=float(event[j]);check(math.isfinite(value) and abs(value-round(value))<=tolerance,'integer_event_domain')
                t=int(round(value));normalized[f][j]=t;window=data['T_f_k'][f][j]
                check(window[0]<=t<=window[-1],'window_boundary')
                # A step at t yields all binary and monotonicity rows, including final w=1.
                counts['binary_and_monotonicity_rows']+=len(window)
            e=normalized[f]
            for j,k in zip(path,path[1:]):
                check(e[k]>=e[j]+data['l_fj'][f][j],'travel_time')
                counts['travel_rows_certified']+=len(data['T_f_k'][f][j])
            departure[path[0]][e[path[0]]]+=1;arrival[path[-1]][e[path[-1]]]+=1
            for j,k in zip(path[1:-1],path[2:]):
                occupancy[j][e[j]]+=1;occupancy[j][e[k]]-=1
            gd=e[path[0]]-data['d_f'][f];ad=e[path[-1]]-data['r_f'][f]-gd
            obj+=data['c_f_g'][f]*gd+data['c_f_a'][f]*ad
        for previous,f in data['mathcal_C']:
            k=data['P_f'][f][0]
            check(k==data['P_f'][previous][-1],'connection_airport')
            check(normalized[f][k]>=normalized[previous][k]+data['s_f'][previous],'aircraft_connection')
            counts['connection_rows_certified']+=len(data['T_f_k'][f][k])
        for ids,key,usage,cumulative in [(airports,'D_k_t',departure,False),(airports,'A_k_t',arrival,False),(sectors,'S_j_t',occupancy,True)]:
            matrix=data[key]
            for index,node in enumerate(ids):
                values=np.zeros(h+1,dtype=np.int64)
                for t,n in usage[node].items():
                    check(1<=t<=h,'event_in_horizon')
                    if 1<=t<=h:values[t]+=n
                if cumulative:np.cumsum(values,out=values)
                caps=matrix.matrix[index,1:] if hasattr(matrix,'matrix') else np.fromiter((float(matrix[node][str(t)]) for t in range(1,h+1)),dtype=float,count=h)
                check(bool(np.all(np.isfinite(caps)) and np.all(caps>=0)),'capacity_data')
                violation=float(np.max(values[1:]-caps));worst=max(worst,violation)
                check(violation<=tolerance,key);counts['capacity_rows_checked']+=h
        error=abs(obj-float(objective));check(math.isfinite(error) and error<=tolerance,'objective')
        return {'passed':not failures,'all_tex_groups_checked':True,'representation':'w[f,j,t]=1 iff t>=event[f,j]; window boundaries included',
                'checks':dict(counts),'max_capacity_violation':worst,'independent_objective':obj,'objective_error':error,'failures':failures,'tolerance':tolerance}
    except (ValueError,TypeError,KeyError,IndexError,OverflowError) as exc:
        return {'passed':False,'all_tex_groups_checked':False,'failures':failures+[str(exc)]}
