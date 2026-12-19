"""Direct physical trip-domain and complete SPM feasibility check."""
import math,collections
def check_solution(data,result):
    C=data['customers'];depot=str(data['depot']);Q=data['Q'];horizon=data['T'];L=data['L'];delta=data['delta'];P=math.ceil(horizon/L);bounds=[min(i*L,horizon) for i in range(P+1)];trips=result['trips'];err=[];tol=1e-6;covered=[];cost=0.
    def check(ok,label):
        if not ok:err.append(label)
    for r in trips:
        seq=r['sequence'];starts=r['service_starts'];slots=r['slots'];a,ret,finish=r['departure'],r['return'],r['finish'];covered.extend(seq)
        check(bool(seq) and len(seq)==len(set(seq)) and all(i in C for i in seq),'distinct nonempty customer path')
        check(len(starts)==len(seq),'one service time per visit')
        check(all(math.isfinite(x) for x in [a,ret,finish,r['cost']]+list(starts)),'finite times/cost')
        check(a>=-tol,'nonnegative departure');load=sum(C[i]['demand'] for i in seq);check(load<=Q+tol,'trip vehicle capacity')
        check(starts[0]>=a+data['driving_time'][depot][seq[0]]-tol,'first customer arrival')
        for k,i in enumerate(seq):
            check(C[i]['earliest']-tol<=starts[k]<=C[i]['latest']+tol,'customer time window')
            if k:check(starts[k]>=starts[k-1]+C[seq[k-1]]['service']+data['driving_time'][seq[k-1]][i]-tol,'travel/service propagation')
        check(abs(ret-starts[-1]-C[seq[-1]]['service']-data['driving_time'][seq[-1]][depot])<=tol,'depot return equality')
        valid=bool(slots) and all(isinstance(u,int) and 0<=u<P for u in slots) and slots==list(range(slots[0],slots[-1]+1));check(valid,'consecutive complete unloading slots')
        if valid:
            check(ret<=bounds[slots[0]]+tol,'return before unloading');check(delta*load<=bounds[slots[-1]+1]-bounds[slots[0]]+tol,'sufficient unloading including truncated final slot')
            check(abs(finish-bounds[slots[-1]+1])<=tol and finish<=horizon+tol,'finish boundary and horizon')
        nodes=[depot]+list(seq)+[depot];rc=sum(data['distance'][i][j] for i,j in zip(nodes,nodes[1:]));check(abs(rc-r['cost'])<=tol,'distance cost');cost+=rc
    check(collections.Counter(covered)==collections.Counter(C.keys()),'45 exact customer coverage')
    for t in set(r['departure'] for r in trips)|set(r['finish'] for r in trips):check(sum(r['departure']<=t<r['finish'] for r in trips)<=data['m'],'46 half-open vehicle occupancy')
    for u in range(P):check(sum(u in r['slots'] for r in trips)<=data['C'],'47 unloading capacity')
    check(math.isfinite(result['objective_value']) and abs(cost-result['objective_value'])<=tol,'44 total distance objective')
    return {'passed':not err,'errors':err[:40],'objective_recomputed':cost,'scope':'all physical trip-domain constraints and all SPM coverage/continuous-time fleet/slot capacity rows'}
