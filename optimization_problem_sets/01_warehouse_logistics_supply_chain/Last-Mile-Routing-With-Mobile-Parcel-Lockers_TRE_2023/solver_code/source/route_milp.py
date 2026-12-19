"""Continuous-time vehicle-specific MILP with pickup loads and optional intermediate depot returns."""
from fractions import Fraction as Q
import gurobipy as gp
from gurobipy import GRB


def solve_milp(d, derived, time_limit):
    sites=list(map(int,derived['I']))
    fleet=d['sets']['M']
    a,b,c=d['weights']
    speed=d['travel_speed']
    cap=d['capacity']
    dist=lambda i,j: float(derived['distance'][i][j])
    cost=lambda i,j: dist(i,j)*d['unit_travel_cost'][str(i)][str(j)]
    dur={i:d['service_time'][str(i)] for i in sites}
    demand={i:derived['task_demand'][i][1] for i in sites}
    env=gp.Env(empty=True)
    env.setParam('OutputFlag',0)
    env.start()
    try:
        with gp.Model(env=env) as m:
            m.Params.Threads=1
            m.Params.TimeLimit=time_limit
            m.Params.MIPGap=0
            x=m.addVars(fleet,vtype=GRB.BINARY)
            enter=m.addVars(fleet,sites,vtype=GRB.BINARY)
            leave=m.addVars(fleet,sites,vtype=GRB.BINARY)
            picks=m.addVars(sites,lb=0,ub=cap)
            arrival=m.addVars(sites,lb=0)
            delay=m.addVars(sites,lb=0)
            legs={(v,i,j,r):m.addVar(vtype=GRB.BINARY) for v in fleet for i in sites for j in sites if i!=j for r in (0,1)}
            def legs_from(v,i):
                return gp.quicksum(z for (k,h,_,_),z in legs.items() if k==v and h==i)
            def legs_to(v,j):
                return gp.quicksum(z for (k,_,h,_),z in legs.items() if k==v and h==j)
            m.addConstr(x.sum()<=d['fleet_limit'])
            for v in fleet:
                m.addConstr(enter.sum(v,'*')==x[v])
                m.addConstr(leave.sum(v,'*')==x[v])
            for i in sites:
                g=derived['task_windows'][i][1]
                m.addConstr(delay[i]>=g['e']-arrival[i])
                m.addConstr(delay[i]>=arrival[i]-g['l'])
                m.addConstr(gp.quicksum(enter[v,i]+legs_to(v,i) for v in fleet)==1)
                for v in fleet:
                    m.addConstr(enter[v,i]+legs_to(v,i)==leave[v,i]+legs_from(v,i))
                    m.addConstr((enter[v,i]==1) >> (arrival[i]>=dist(0,i)/speed))
                    m.addConstr((enter[v,i]==1) >> (picks[i]==demand[i]))
            fare=gp.quicksum(cost(0,i)*enter[v,i]+cost(i,0)*leave[v,i] for v in fleet for i in sites)
            for (v,i,j,r),z in legs.items():
                travel=dist(i,j) if not r else dist(i,0)+dist(0,j)
                fare+=z*(cost(i,j) if not r else cost(i,0)+cost(0,j))
                m.addConstr((z==1) >> (arrival[j]>=arrival[i]+dur[i]+travel/speed))
                m.addConstr((z==1) >> (picks[j]==demand[j]+(0 if r else picks[i])))
            fixed=gp.quicksum(d['fixed_cost'][str(v)]*x[v] for v in fleet)
            m.setObjective(a*fixed+b*fare+c*delay.sum(),GRB.MINIMIZE)
            m.optimize()
            if m.Status != GRB.OPTIMAL:
                raise RuntimeError(f'Gurobi stopped with status {m.Status} before closing the global bound.')
            return dict(status='optimal',native_status=m.Status,primal=m.ObjVal,bound=m.ObjBound,
                        relative_gap=m.MIPGap,nodes=int(m.NodeCount),runtime=m.Runtime,
                        engine_version=list(gp.gurobi.version()))
    finally:
        env.dispose()
