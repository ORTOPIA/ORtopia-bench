"""Direct full-state Gurobi SOCP of the frozen local problem (14)-(15)."""
from pathlib import Path
import argparse,json,math
from fractions import Fraction as F
import gurobipy as gp
from gurobipy import GRB
def n(x):return float(F(str(x)))
def solve(d,limit):
    assert d['disturbance']==[0,0] and d['edges']==[[0,1]] and d['nearest_neighbor']==0 and d['history']==[] and d['t']==0
    H=d['H'];dt=n(d['dt']);head=n(d['h']);ki=n(d['ki']);length=n(d['l']);beta=n(d['beta'])
    z=d['tube'];weights=list(map(n,z['half_widths']));G=z['generators'];K=list(map(n,d['K']))
    supports=[sum(w*abs(sum(k*v for k,v in zip(row,g))) for w,g in zip(weights,G)) for row in [K,[1,0],[0,1]]]
    ubound=(n(d['actual_input'][0])+supports[0],n(d['actual_input'][1])-supports[0])
    bounds=[(n(row[0])+supports[i+1],n(row[1])-supports[i+1]) for i,row in enumerate(d['actual_state_bounds'])]
    assert all(a<=b for a,b in [ubound,*bounds]) and limit<=3600
    m=gp.Model();m.Params.OutputFlag=0;m.Params.TimeLimit=limit;m.Params.Threads=1;m.Params.NumericFocus=2;m.Params.BarQCPConvTol=1e-10
    neg=-GRB.INFINITY
    x=[m.addVars(H+1,lb=a,ub=b,name=name) for (a,b),name in zip(bounds,['p','v'])]
    u=m.addVars(H,lb=ubound[0],ub=ubound[1],name='u');e=m.addVars(H+1,lb=neg,name='e');s=m.addVars(H+1,lb=neg,name='sliding')
    S=m.addVars(H+1,lb=neg,name='coupled');ts=m.addVars(H,name='spacing_cost');tu=m.addVars(H,name='control_cost');tx=m.addVars(H,name='tracking_cost')
    z1=m.addVars(H,lb=neg,name='weighted_tracking_1');z2=m.addVars(H,lb=neg,name='weighted_tracking_2')
    L=[[n(a) for a in row] for row in d['norm_factor']]
    for i in [0,1]:m.addConstr(x[i][0]==n(d['nominal_state'][i]))
    for j in range(H+1):
        m.addConstr(e[j]==x[0][j]-n(d['neighbor_assumed_state'][j][0])+length+head*x[1][j])
        m.addConstr(s[j]==e[j]+ki*dt*gp.quicksum(e[ii] for ii in range(j+1)))
        m.addConstr(S[j]==beta*n(d['neighbor_assumed_slide'][j])-s[j])
        if j==H:continue
        m.addConstr(x[0][j+1]==x[0][j]+dt*x[1][j]);m.addConstr(x[1][j+1]==x[1][j]+dt*u[j])
        for sign in [-1,1]:
            m.addConstr(ts[j]>=sign*math.sqrt(n(d['Q']))*S[j]);m.addConstr(tu[j]>=sign*math.sqrt(n(d['R']))*u[j])
        for zvar,row in zip((z1,z2),L):m.addConstr(zvar[j]==gp.quicksum(row[i]*(x[i][j]-n(d['own_assumed_state'][j][i])) for i in [0,1]))
        m.addQConstr(z1[j]*z1[j]+z2[j]*z2[j]<=tx[j]*tx[j])
    m.addConstr(S[H]==0);m.setObjective(ts.sum()+tu.sum()+tx.sum(),GRB.MINIMIZE);m.optimize()
    out={'instance_id':d['metadata']['instance_id'],'native_status':m.Status,'incumbents':m.SolCount,'runtime_seconds':m.Runtime,
         'status':'OPTIMAL' if m.Status==GRB.OPTIMAL else str(m.Status),'scope':'deterministic single-time local horizon problem','global_closed_loop_claim':False}
    if m.SolCount:
        X=[[x[0][j].X,x[1][j].X] for j in range(H+1)]
        out.update(objective_value=m.ObjVal,u=[u[j].X for j in range(H)],state=X,spacing=[e[j].X for j in range(H+1)],sliding=[s[j].X for j in range(H+1)],
                  coupled=[S[j].X for j in range(H+1)],cost_terms=[[c[j].X for c in (ts,tu,tx)] for j in range(H)])
    m.dispose();return out
