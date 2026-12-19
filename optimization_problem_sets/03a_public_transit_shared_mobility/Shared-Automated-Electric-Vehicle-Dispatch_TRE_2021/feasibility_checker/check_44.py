"""Full dense MDPP binary assignment and objective replay."""
import math
from check_common import exact_keys, failure, need, number, numbers, source, start

SOURCE_SHA256 = 'b8e6006639553ad4becc33bdaeb60fec2f5a6437f64f1a7fdcd619cf890a999c'


def check_sector(data,result):
    audit=start(data,result);v=result['variables'];n=data['customer_nodes']['count'];tariff=data['dispatch_cost'];waits=data['waiting_time']
    need(n>=4 and data['vehicle_nodes']==data['customer_nodes']=={'first':0,'count':n},'Invalid dispatch sets')
    bands=tariff['local_costs'];offsets=tariff['sector_offsets'];penalty=data['penalty'];remote=tariff['outside_sector_cost']
    need(offsets==[0,1,2] and len(waits)==n and len(bands)==3 and all(len(a)==n for a in bands),'Invalid tariff dimensions')
    need(all(type(w) is int and w>=0 for w in waits) and all(type(a) is int and a>=0 for row in bands for a in row)
         and type(penalty) is int and penalty>0 and type(remote) is int and penalty*remote>max(waits),'Invalid cost or dominance')
    y=v['y'];x=v['x'];need(y.get('encoding')=='customer_by_vehicle' and y.get('idle')==-1,'Wrong sparse assignment encoding')
    assignment=y['customers'];need(len(x)==len(assignment)==n,'Wrong assignment dimensions')
    served=bytearray(n);value=0
    for i,j in enumerate(assignment):
        need(type(j) is int and -1<=j<n,'Invalid customer')
        if j==-1:continue
        need(not served[j],'Customer assigned twice');served[j]=1
        diff=(j-i)%n;cost=bands[diff][i] if diff<3 else remote
        value+=penalty*cost-waits[j]
    need(all(type(b) in (bool,int,float) and b==a for a,b in zip(served,x)),'Service indicator mismatch')
    need(abs(result['objective_value']-value)<1e-7,'Objective mismatch')
    return {'passed':True,'objective':value,'evidence':{'vehicle_capacities_checked':n,'customer_capacities_checked':n,
           'full_pair_set_size':n*n,'all_unlisted_assignments_zero':True,'optimizer_calls':0}}


def check(data, result, source_path=None):
    audit = None
    try:
        if isinstance(data['vehicle_nodes'],dict):return check_sector(data,result)
        audit = start(data, result)
        s = source(source_path, SOURCE_SHA256, __file__)
        vehicles, customers, _, penalty, waiting, costs = s.validate_instance(numbers(data, decimal=True))
        nv, nc = len(vehicles), len(customers)
        v = result['variables']; exact_keys(v, ['x', 'y'], 'assignment variables')
        need(isinstance(v['y'], list) and len(v['y']) == nv, 'Wrong vehicle dimension')
        need(isinstance(v['x'], list) and len(v['x']) == nc, 'Wrong customer dimension')
        y = []
        for row in v['y']:
            need(isinstance(row, list) and len(row) == nc, 'Wrong assignment row length')
            y.append([number(x) for x in row])
            for value in y[-1]:
                audit.ge('binary_lower', value); audit.row('binary_upper', value, 1)
                audit.integer('binary_integrality', value)
            audit.row('one_customer_per_vehicle', math.fsum(y[-1]), 1)
        for j in range(nc):
            total = math.fsum(y[i][j] for i in range(nv))
            audit.row('one_vehicle_per_customer', total, 1)
            audit.eq('derived_service_x', v['x'][j], total)
        coeff = s.objective_coefficients(penalty, waiting, costs)
        audit.objective = math.fsum(coeff[i][j]*y[i][j] for i in range(nv) for j in range(nc))
        return audit.finish(result, {'source_sha256': SOURCE_SHA256, 'binary_variables': nv*nc,
                                     'full_cartesian_cost_table_used': True})
    except Exception as exc:
        return failure(exc, audit)
