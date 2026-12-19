import json
import math
import time as time_module
import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)


GRB_STATUS = {
    1: 'LOADED', 2: 'OPTIMAL', 3: 'INFEASIBLE', 4: 'INF_OR_UNBD',
    5: 'UNBOUNDED', 6: 'CUTOFF', 7: 'ITERATION_LIMIT', 8: 'NODE_LIMIT',
    9: 'TIME_LIMIT', 10: 'SOLUTION_LIMIT', 11: 'INTERRUPTED', 12: 'NUMERIC',
    13: 'SUBOPTIMAL', 14: 'INPROGRESS', 15: 'USER_OBJ_LIMIT',
}

def solve(data,time_limit=3600):
    if data.get("synchronized_fleet_layout")=="individual-corridor-seat-v1":
        from microtransit import solve_adjustable_fleet
        return solve_adjustable_fleet(data,time_limit)
    if data.get("corridor_request_population"):
        from microtransit import solve_transit_fleet
        return solve_transit_fleet(data,transit_source_solve,time_limit)
    return transit_source_solve(data,time_limit)

def transit_source_solve(data,time_limit=3600,return_model=False):
    start = time_module.time()
    try:
        network = data['network']
        nodes = network['nodes']
        distance_matrix = network['t_ij']
        cost_matrix = network['c_ij']  # 02 line 33: cost is distinct from time
        vehicles = data['vehicles']
        requests = data['requests']
        parameters = data['parameters']
        alpha = parameters['alpha']
        beta = parameters['beta']
        theta = parameters['theta']
        delta = parameters['delta']
        dmax = parameters['d_max']
        M = parameters['M']
        N = [node['id'] for node in nodes]
        K = [v['id'] for v in vehicles]
        R = [req['id'] for req in requests]
        node_index = {nid: idx for idx, nid in enumerate(N)}
        vehicle_capacity = {v['id']: v['u_k'] for v in vehicles}
        vehicle_origin = {v['id']: v['O_k'] for v in vehicles}
        vehicle_destination = {v['id']: v['D_k'] for v in vehicles}
        request_pickup = {req['id']: req['p_r'] for req in requests}
        request_delivery = {req['id']: req['d_r'] for req in requests}
        request_quantity = {req['id']: req['q_r'] for req in requests}
        if any(len(ids)!=len(set(ids)) for ids in [N,K,R]):
            raise ValueError('Node, vehicle and request IDs must be unique')
        if 'A' in network:
            A = [tuple(edge) for edge in network['A']]
        elif network.get('complete_graph') is True:
            A = [(i,j) for i in N for j in N if i!=j]
        else:
            raise ValueError('Missing explicit network.A or complete_graph=true; do not invent arcs')
        arcset=set(A)
        if len(arcset)!=len(A) or any(len(a)!=2 or a[0] not in N or a[1] not in N for a in A):
            raise ValueError('A must contain distinct pairs of existing node IDs')
        if any((j,i) not in arcset for i,j in A):
            raise ValueError('02 lines 61-67 require the reverse of every arc')
        for matrix in [distance_matrix,cost_matrix]:
            if len(matrix)!=len(N) or any(len(row)!=len(N) for row in matrix):
                raise ValueError('t_ij/c_ij must follow the network.nodes order and be square')
            if any(not isinstance(v,(int,float)) or not math.isfinite(v) for row in matrix for v in row):
                raise ValueError('Nonfinite travel-time/cost coefficient')
        if any(v not in N for table in [vehicle_origin,vehicle_destination,request_pickup,request_delivery] for v in table.values()):
            raise ValueError('Origin/destination/pickup/delivery node missing from N')
        if any(not isinstance(v,(int,float)) or not math.isfinite(v) for v in [alpha,beta,theta,delta,dmax,M]+list(vehicle_capacity.values())+list(request_quantity.values())):
            raise ValueError('Nonfinite model coefficient')
        t = distance_matrix
        # Preserve supplied M exactly. No unproved bound on all node times.

        model = gp.Model('VRP_with_Transfers')
        model.Params.OutputFlag = 0
        model.Params.TimeLimit = 3600
        model.Params.Threads = 2

        X = model.addVars(A, K, vtype=GRB.BINARY, name='X')
        Y = model.addVars(A, K, R, vtype=GRB.BINARY, name='Y')
        TV = model.addVars(N, K, lb=0.0, vtype=GRB.CONTINUOUS, name='TV')
        TP = model.addVars(N, R, lb=0.0, vtype=GRB.CONTINUOUS, name='TP')
        U = model.addVars(N, K, lb=0.0, ub=dmax, vtype=GRB.CONTINUOUS, name='U')
        S = model.addVars(A, K, lb=0.0, ub=dmax, vtype=GRB.CONTINUOUS, name='S')
        Z = model.addVars(A, K, lb=0.0, vtype=GRB.CONTINUOUS, name='Z')
        ti = [(r, i, k, l) for r in R for i in N for k in K for l in K if k != l]
        F = model.addVars(ti, vtype=GRB.BINARY, name='F')
        V = model.addVars(K, R, vtype=GRB.BINARY, name='V')
        W = model.addVars(K, R, lb=0.0, ub=M, vtype=GRB.CONTINUOUS, name='W')

        dist_cost = gp.quicksum(alpha * cost_matrix[node_index[i]][node_index[j]] * X[i,j,k] for (i,j) in A for k in K)
        wait_cost = gp.quicksum(beta * request_quantity[r] * TP[request_pickup[r], r] for r in R)
        trav_cost = gp.quicksum(theta * request_quantity[r] * cost_matrix[node_index[i]][node_index[j]] * Y[i,j,k,r] for (i,j) in A for k in K for r in R)
        tran_cost = gp.quicksum(delta * U[i, k] for i in N for k in K)
        model.setObjective(dist_cost + wait_cost + trav_cost + tran_cost, GRB.MINIMIZE)

        for k in K:
            model.addConstr(gp.quicksum(X[vehicle_origin[k],j,k] for j in N if (vehicle_origin[k],j) in arcset) == 1)
        for k in K:
            model.addConstr(gp.quicksum(X[j,vehicle_destination[k],k] for j in N if (j,vehicle_destination[k]) in arcset) == 1)
        for k in K:
            for i in N:
                if i != vehicle_origin[k] and i != vehicle_destination[k]:
                    model.addConstr(gp.quicksum(X[i,j,k] for j in N if (i,j) in arcset) - gp.quicksum(X[j,i,k] for j in N if (j,i) in arcset) == 0)
        for r in R:
            pr = request_pickup[r]
            model.addConstr(gp.quicksum(Y[pr,j,k,r] for j in N if (pr,j) in arcset for k in K) == 1)
        for r in R:
            dr = request_delivery[r]
            model.addConstr(gp.quicksum(Y[j,dr,k,r] for j in N if (j,dr) in arcset for k in K) == 1)
        for r in R:
            pr, dr = request_pickup[r], request_delivery[r]
            for i in N:
                if i != pr and i != dr:
                    model.addConstr(gp.quicksum(Y[i,j,k,r] for j in N if (i,j) in arcset for k in K) - gp.quicksum(Y[j,i,k,r] for j in N if (j,i) in arcset for k in K) == 0)
        for (i,j) in A:
            for k in K:
                model.addConstr(gp.quicksum(request_quantity[r]*Y[i,j,k,r] for r in R) <= vehicle_capacity[k]*X[i,j,k])
        for (i,j) in A:
            for r in R:
                model.addConstr(gp.quicksum(Y[i,j,k,r] for k in K) <= 1)
        for k in K:
            dk = vehicle_destination[k]
            model.addConstr(gp.quicksum(Y[j,dk,k,r] for r in R for j in N if (j,dk) in arcset) == 0)
        for r in R:
            for (i,j) in A:
                model.addConstr(TP[i,r] + t[node_index[i]][node_index[j]] <= TP[j,r] + (1 - gp.quicksum(Y[i,j,k,r] for k in K))*M)
        for r in R:
            model.addConstr(TP[request_pickup[r],r] <= TP[request_delivery[r],r])
        for k in K:
            model.addConstr(TV[vehicle_origin[k],k] == 0)
        for i in N:
            for k in K:
                model.addConstr(TV[i,k] <= (gp.quicksum(X[j,i,k] for j in N if (j,i) in arcset) + gp.quicksum(X[i,j,k] for j in N if (i,j) in arcset))*M)
        for k in K:
            for (i,j) in A:
                model.addConstr(Z[i,j,k] - Z[j,i,k] == 0)
                model.addConstr(Z[i,j,k] <= (X[i,j,k]+X[j,i,k])*M)
                model.addConstr(Z[i,j,k] <= TV[i,k] + t[node_index[i]][node_index[j]]*X[i,j,k] + S[i,j,k])
                model.addConstr(Z[i,j,k] >= TV[i,k] + t[node_index[i]][node_index[j]]*X[i,j,k] + S[i,j,k] - (1-(X[i,j,k]+X[j,i,k]))*M)
        for k in K:
            for (i,j) in A:
                model.addConstr(S[i,j,k] <= X[i,j,k]*M)
                model.addConstr(S[i,j,k] <= U[i,k])
                model.addConstr(S[i,j,k] >= U[i,k] - (1-X[i,j,k])*M)
        for k in K:
            for r in R:
                pr = request_pickup[r]
                model.addConstr(V[k,r] == gp.quicksum(Y[pr,j,k,r] for j in N if (pr,j) in arcset))
        for r in R:
            pr = request_pickup[r]
            model.addConstr(TP[pr,r] == gp.quicksum(W[k,r] for k in K))
        for k in K:
            for r in R:
                pr = request_pickup[r]
                model.addConstr(W[k,r] <= V[k,r]*M)
                model.addConstr(W[k,r] <= TV[pr,k])
                model.addConstr(W[k,r] >= TV[pr,k] - (1-V[k,r])*M)
        for r in R:
            for i in N:
                for k in K:
                    for l in K:
                        if k != l:
                            in_k = gp.quicksum(Y[j,i,k,r] for j in N if (j,i) in arcset)
                            out_l = gp.quicksum(Y[i,j,l,r] for j in N if (i,j) in arcset)
                            model.addConstr(in_k + out_l <= F[r,i,k,l] + 1)
                            model.addConstr(F[r,i,k,l] <= in_k)
                            model.addConstr(F[r,i,k,l] <= out_l)
        for i in N:
            for k in K:
                model.addConstr(U[i,k] <= gp.quicksum(F[r,i,k,l]+F[r,i,l,k] for r in R for l in K if l!=k)*M)
        for i in N:
            for k in K:
                for l in K:
                    if k != l:
                        for r in R:
                            model.addConstr(TV[i,k]-(TV[i,l]+U[i,l]) <= (1-F[r,i,k,l])*M)
                            model.addConstr(TV[i,l]-(TV[i,k]+U[i,k]) <= (1-F[r,i,k,l])*M)

        if return_model:return model
        model.optimize()
        validation=_validation.audit_gurobi_model(model) if model.SolCount else None
        values={v.VarName:v.X for v in model.getVars()} if model.SolCount else {}
        status_str = 'validation_failed' if validation is not None and not validation['passed'] else GRB_STATUS.get(model.Status, str(model.Status))
        obj_val = None
        if model.SolCount > 0:
            obj_val = model.ObjVal
        return {
            'status': status_str.lower(),
            'objective_value': obj_val,
            'validation':validation,'decision_values':values,
            'solve_time': round(time_module.time() - start, 4)
        }
    except (KeyError, ValueError) as e:
        return {'status': 'missing_input', 'objective_value': None, 'error': str(e)}
    except Exception as e:
        return {'status': 'runtime_error', 'objective_value': None, 'error': str(e)}

if __name__ == '__main__':
    import argparse
    from pathlib import Path
    parser=argparse.ArgumentParser()
    parser.add_argument('--instance',required=True)
    parser.add_argument('--output',required=True)
    args=parser.parse_args()
    result=solve(json.loads(Path(args.instance).read_text(encoding='utf-8-sig')))
    Path(args.output).write_text(json.dumps(result,indent=2,ensure_ascii=False),encoding='utf-8')
