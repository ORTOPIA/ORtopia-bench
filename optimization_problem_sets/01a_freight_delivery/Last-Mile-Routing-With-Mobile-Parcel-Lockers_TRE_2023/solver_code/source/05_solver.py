"""Solve the user-selected mobile parcel locker problem, including location selection and routing."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from locker_locations import upstream
from route_dp import solve


def json_number(x):
    if isinstance(x,Fraction):
        return int(x) if x.denominator==1 else str(x)
    raise TypeError(f'Unsupported value: {type(x).__name__}')


def ray_locations(data):
    """Recover the same minimum cover and its exact one-dimensional metric."""
    customers=data['sets']['N']
    coords={n:data['customer_coordinates'][str(n)]['1'][0] for n in customers}
    groups=[]
    for n in sorted(customers,key=lambda k:coords[k]):
        if not groups or coords[n]-coords[groups[-1][-1]]>2:
            groups.append([])
        groups[-1].append(n)
    sites=list(range(1,len(groups)+1))
    centres=[0]
    labels={}
    representatives=[]
    for i,group in zip(sites,groups):
        total=sum(coords[n] for n in group)
        assert total%len(group)==0
        centre=total//len(group)
        assert centre-centres[-1]>=5
        centres.append(centre)
        representatives.append(group[0])
        for n in group:
            assert abs(coords[n]-centre)<=1
            labels[n]={1:i}
    location={'P':len(sites),'I':sites,'V':[0]+sites,'g':{i:[centres[i],0] for i in sites},
              'b':labels,'metric':{'kind':'absolute_coordinate_difference','ordered_coordinates':centres},
              'U_i':{i:[1] for i in sites},'task_windows':{i:{1:{'e':data['parking_windows'][str(i)]['E'],'l':data['parking_windows'][str(i)]['L']}} for i in sites},
              'task_demand':{i:{1:1} for i in sites}}
    proof={'minimum_P_lower_bound':len(sites),'minimum_P_attained':len(sites),'representative_customers':representatives}
    return location,proof,centres


def ray_routes(data, location, centres):
    """Chronological routing DP on contiguous groups of unit parcel tasks."""
    sites=location['I'];n=len(sites);cap=data['capacity'];unit=data['unit_travel_cost']['0']['0']
    assert data['travel_speed']==1 and data['distance_contract']['depot_xy']==[0,0] and cap>=1
    assert all(data['derived']['task_demand'][str(i)]['1']==1 for i in sites)
    assert all(len(row)==n+1 and all(c==unit for c in row.values()) for row in data['unit_travel_cost'].values())
    assert unit>0 and min(data['weights'])>0
    # A contiguous depot trip ending at j travels at least 2*x[j].
    # Store the first visited site for each optimal prefix; ties use full loads.
    cost=[0]*(n+1);before=[0]*(n+1)
    for j in sites:
        prev=min(range(max(0,j-cap),j),key=lambda k:(cost[k],k))
        cost[j]=cost[prev]+2*centres[j]
        before[j]=prev
    high=n;clock=0;visits=[{'site':0,'arrival_ticks':0,'initial_depot':True}]
    while high:
        first=before[high]+1
        previous=0
        for i in range(first,high+1):
            travel=centres[i]-centres[previous]
            window=location['task_windows'][i][1]
            arrival=max(clock+travel,window['e'])
            assert arrival<=window['l']
            visits[-1]['departure_ticks']=arrival-travel
            visits.append({'site':i,'arrival_ticks':arrival,'load_since_reload':i-first+1,'penalty_ticks':0})
            clock=arrival+data['service_time'][str(i)]
            previous=i
        visits[-1]['departure_ticks']=clock
        clock+=centres[high]
        high=before[high]
        visits.append({'site':0,'arrival_ticks':clock,'reload' if high else 'final_return':True})
    a,b,_=data['weights']
    fleet=data['sets']['M'];fixed=data['fixed_cost'];vehicle=min(fleet,key=lambda m:(fixed[str(m)],m))
    assert len(fleet)>=1 and min(fixed.values())>0 and data['fleet_limit']>=1
    # Every trip crossing edge i can serve at most cap unit tasks beyond i.
    # Matching this cut bound certifies the prefix restriction against arbitrary
    # routes, backward moves, depot reloads and alternative vehicle assignments.
    crossings=sum(2*(centres[i]-centres[i-1])*((n-i+cap)//cap) for i in sites)
    assert cost[n]==crossings
    obj=a*fixed[str(vehicle)]+b*unit*cost[n]
    return {'objective':str(obj),'ticks_per_minute':1,'total_travel_distance':cost[n],
            'routes':[{'vehicle':vehicle,'weighted_cost':str(obj),'visits':visits}]}


def solve_instance(raw):
    data=json.loads(raw)
    if data.get('mathematical_model_sha256')!='cf32ed5513e99b461600f16f9ade793249be698430278e7a52fb67ad17b6a993':
        raise ValueError('Input belongs to a different mathematical model')
    if data.get('source_family')=='capacitated_locker_ray':
        derived,location_proof,centres=ray_locations(data)
        routes=ray_routes(data,derived,centres)
    else:
        derived,location_proof,service,demand,windows,distance=upstream(
            data,sorted(data['sets']['N']),sorted(data['sets']['M']))
        routes=solve(data,derived,service,demand,windows,distance)
    return dict(instance_id=data['instance_id'],status='globally_optimal_approved_chronological_routes',
                input_sha256=sha256(raw).hexdigest(),location_and_tasks=derived,
                location_certificate=location_proof,**routes)


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--instance',required=True,type=Path)
    cli.add_argument('--output',required=True,type=Path)
    args=cli.parse_args()
    answer=solve_instance(args.instance.read_bytes())
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(answer,indent=2,default=json_number)+'\n',encoding='utf8')
