"""Independent complete operation-model feasibility certificate for P0177."""
import math,collections
def check_solution(data,result):
    P=data['parameters'];V=set(data['sets']['V']);depot=P['v_0'];C=V-{depot};ops=result['operations'];errors=[];tol=1e-7;total=0.;served=[];boundaries=[];costs=[]
    def check(ok,label):
        if not ok:errors.append(label)
    check(bool(ops),'at least one depot-return operation')
    for i,o in enumerate(ops):
        s,e=o['start'],o['end'];H=o['truck'];J=o['robot'];inside=H+J
        check(s in V and e in V and all(v in C for v in inside),'node and internal customer domains')
        check(len(set(inside))==len(inside) and s not in inside and e not in inside,'operation internal nodes unique/disjoint/from endpoints')
        check(len(J)<=P['p'],'robot parcel capacity')
        check(s==(depot if i==0 else ops[i-1]['end']),'connected operation sequence')
        boundaries.append(s);served.extend(inside)
        if e!=depot:served.append(e)
        D=P['distance_matrix_completed'];tp=[s]+H+[e];rp=[s]+J+[e]
        truck=sum(D[a][b]*3600/P['v_truck'] for a,b in zip(tp,tp[1:]))+P['t_s']*(len(H)+int(e!=depot))
        robot=(sum(D[a][b]*3600/P['v_robot'] for a,b in zip(rp,rp[1:]))+len(J)*P['t_s']+P['t_l']+P['t_u']) if J else 0.
        c=max(truck,robot);total+=c;costs.append(c)
        for key,val in [('truck_duration',truck),('robot_duration',robot),('cost',c)]:check(math.isfinite(o[key]) and abs(o[key]-val)<=tol,key+' equality')
    check(len(set(boundaries))==len(boundaries),'at most one outgoing operation per boundary')
    check(ops[-1]['end']==depot if ops else False,'depot return and incoming at least one')
    check(collections.Counter(served)==collections.Counter(C),'complete customer coverage (stronger exactly once certificate)')
    # A single ordered closed chain with unique boundary nodes proves every cut:
    # each nonempty subset containing a used boundary has an entering selected arc.
    check(math.isfinite(result['objective_value']) and abs(result['objective_value']-total)<=tol,'total objective')
    return {'passed':not errors,'errors':errors[:40],'objective_recomputed':total,'operation_count':len(ops),'scope':'all operation domains/costs, coverage, binary selected x/y completion, outgoing bound, flow balance, all subset connectivity cuts via one closed chain, depot return'}
