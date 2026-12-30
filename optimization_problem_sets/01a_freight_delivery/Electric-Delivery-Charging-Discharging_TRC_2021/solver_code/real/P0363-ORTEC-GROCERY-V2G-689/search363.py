from raw363 import *
from ortools.constraint_solver import pywrapcp as cp
from ortools.constraint_solver import routing_enums_pb2 as enums
import os,time
nodes=[0]+C; order={k:i for i,k in enumerate(nodes)}
mgr=cp.RoutingIndexManager(n+1,K,0)
solver=cp.RoutingModel(mgr)
dia=[[m['t'][str(i)][str(j or end)]for j in nodes] for i in nodes]
dwell=[[d+m['s'][str(i)]for d in row] for i,row in zip(nodes,dia)]
costid=solver.RegisterTransitMatrix(dia)
solver.SetArcCostEvaluatorOfAllVehicles(costid)
solver.AddDimension(costid,0,int(m['B']/ratio),True,'battery')
demand=solver.RegisterUnaryTransitVector([m['q'][str(i)] for i in nodes])
solver.AddDimension(demand,0,m['Q'],True,'load')
duration=solver.RegisterTransitMatrix(dwell)
solver.AddDimension(duration,45000,45000,True,'time')
clock=solver.GetDimensionOrDie('time')
for i in C:
    j=mgr.NodeToIndex(order[i])
    clock.CumulVar(j).SetRange(m['e'][str(i)],m['l'][str(i)])
pr=cp.DefaultRoutingSearchParameters()
pr.local_search_metaheuristic=enums.LocalSearchMetaheuristic.GUIDED_LOCAL_SEARCH
pr.time_limit.seconds=int(sys.argv[1]) if len(sys.argv)>1 else 900
pr.lns_time_limit.nanos=90000000;pr.lns_time_limit.seconds=0
pr.sat_parameters.num_search_workers=1
pr.guided_local_search_lambda_coefficient=.125
for key in ['use_relocate_expensive_chain','use_exchange_pair','use_cross_exchange','use_global_cheapest_insertion_path_lns']:
    if hasattr(pr.local_search_operators,key):setattr(pr.local_search_operators,key,3)
pr.use_cp_sat=2
solver.CloseModelWithParameters(pr)
assignment=solver.ReadAssignmentFromRoutes([[order[i] for i in r]for r in start],True)
assert assignment is not None
best=assignment.ObjectiveValue()
assert best==sum(map(value,start))
print('baseline',best,flush=True)
begin=time.monotonic();visited=0
def save():
    global best,visited
    visited+=1
    val=solver.CostVar().Value()
    if val>=best:return
    routes=[]
    for k in range(K):
        j=solver.Start(k);route=[]
        while not solver.IsEnd(j):
            j=solver.NextVar(j).Value()
            if not solver.IsEnd(j):route.append(nodes[mgr.IndexToNode(j)])
        routes.append(route)
    assert sum(value(r)for r in routes)==val
    best=val
    P('next.tmp').write_text(''.join(' '.join(map(str,r))+'\n' for r in routes))
    os.replace('next.tmp','best.txt')
    print('improved',best,float(best*ratio*cost),visited,round(time.monotonic()-begin,2),flush=True)
solver.AddAtSolutionCallback(save)
res=solver.SolveFromAssignmentWithParameters(assignment,pr)
print('done',res.ObjectiveValue() if res else None,best,visited,time.monotonic()-begin)
