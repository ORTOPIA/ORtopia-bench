from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'I011'
ANSWER=PROJECT/'solutions'/'real'/'I011'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0173'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import gurobipy as gp
from gurobipy import GRB
import numpy as np,json,sys
from pathlib import Path
F=DATA
x=json.loads((INPUT).read_bytes());d=json.loads((RESULT).read_bytes())['decisions']
tr=x['trips'];n=len(tr);I=range(n);H=1440;S=range(3)
T=x['road_minutes'];W=np.array(x['road_Wh'])/1000
E=np.array([t['energy_Wh']/1000 for t in tr]);O=np.array([t['origin']for t in tr]);D=np.array([t['dest']for t in tr])
lo=x['lower_bus_Wh']/1000;hi=x['upper_bus_Wh']/1000
ps=x['charger_profile_kW'];cs=x['charger_cost_EUR'];K=range(len(ps));annual=1/5475
arcs=[(i,j) for i in I for j in I if tr[j]['b']>=tr[i]['e']+T[D[i]][O[j]]]
A={i:[j for j in I if (i,j)in arcs]for i in I};B={i:[j for j in I if(j,i)in arcs]for i in I}
def solve(BIN=10,index=-1):
 env=gp.Env(empty=True);env.setParam('OutputFlag',0);env.start()
 m=gp.Model(env=env);m.Params.OutputFlag=1;m.Params.Threads=1;m.Params.TimeLimit=1050;m.Params.MIPGap=.00002;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-8;m.Params.Seed=228;m.Params.SoftMemLimit=4;m.Params.MIPFocus=3
 m.Params.LogFile=f'event173_{index}.log'
 z=m.addVars(arcs,vtype=GRB.BINARY);start=m.addVars(n,vtype=GRB.BINARY,obj=500000*annual);finish=m.addVars(n,vtype=GRB.BINARY)
 q=m.addVars(n,lb=lo,ub=hi);h=m.addVars(arcs,ub=hi)
 ti=m.addVars(3,6,vtype=GRB.INTEGER,obj={(s,k):cs[k]*annual for k in K for s in S})
 if index>=0:
  for b in S:
   for j in K:
    if j!=index:ti[b,j].UB=0
    m.addConstr(ti[b,j]<=n)
  powerLimit=min(270,ps[index])
 else:powerLimit=270
 for s in S:m.addConstr(gp.quicksum(ti[s,k]*ps[k] for k in K)<=900)
 for i,j in arcs:
  m.addConstr(h[i,j]<=hi*z[i,j]);m.addConstr(h[i,j]>=(lo+W[D[i],O[j]]+E[j])*z[i,j])
 stops=sorted(set(range(0,H+1,10))|{row['b']for row in tr}|{row['e']+T[row['dest']][r]for row in tr for r in S if row['e']+T[row['dest']][r]<H})
 lengths=[b-a for a,b in zip(stops,stops[1:])]
 L=range(len(lengths));loads={(s,t):[] for s in S for t in L}
 power=powerLimit/60
 idle={}
 oldarc=set()
 for row in d['routes']:
  for a,b in zip(row,row[1:]):oldarc.add((a['trip'],b['trip']))
 m.addConstr(start.sum()>=5)
 for i,j in arcs:z[i,j].Start=int((i,j) in oldarc)
 for i in I:
  m.addConstr(start[i]+gp.quicksum(z[j,i] for j in B[i])==1);m.addConstr(finish[i]+gp.quicksum(z[i,j]for j in A[i])==1)
  m.addConstr(q[i]<=(hi-W[0,O[i]])*start[i]+gp.quicksum(h[j,i]-W[D[j],O[i]]*z[j,i]for j in B[i])-E[i])
  e=tr[i]['e'];dest=D[i];qexit=m.addVar(ub=hi);m.addConstr(qexit>=lo*finish[i]);m.addConstr(qexit<=hi*finish[i])
  yt=[];yd=[]
  for t in L:
   a=stops[t];b=stops[t+1]
   if b<=e:continue
   ends=[(j,min(b,tr[j]['b'])-max(a,e+T[dest][O[j]]))for j in A[i] if min(b,tr[j]['b'])>max(a,e+T[dest][O[j]])]
   if ends:
    r=m.addVar();m.addConstr(r<=power*gp.quicksum(dur*z[i,j]for j,dur in ends));yt.append(r);loads[dest,t].append(r);idle[i,t,dest]=r
   if b>e+T[dest][0]:
    r=m.addVar();m.addConstr(r<=power*(b-max(a,e+T[dest][0]))*finish[i]);yd.append(r);loads[0,t].append(r);idle[i,t,0]=r
  m.addConstr(q[i]+gp.quicksum(yt)<=hi)
  m.addConstr(q[i]+gp.quicksum(yt)>=gp.quicksum(h[i,j]for j in A[i])+qexit+W[dest,0]*finish[i])
  m.addConstr(qexit+gp.quicksum(yd)>=hi*finish[i])
 m.addConstr(gp.quicksum(v for vv in loads.values()for v in vv)>=sum(E)+gp.quicksum(start[i]*W[0,O[i]]+finish[i]*W[D[i],0]for i in I)+gp.quicksum(W[D[i],O[j]]*z[i,j]for i,j in arcs))
 pv=m.addVars(3,ub=1000,obj=1250*annual);bat=m.addVars(3,ub=1000,obj=250*annual)
 for s in S:
  use={t:gp.quicksum(loads[s,t])for t in L}
  for t in L:
   m.addConstr(use[t]<=gp.quicksum((min(270,ps[k])if s==0 else ps[k])*ti[s,k]for k in K)*lengths[t]/60)
   m.addConstr(use[t]<=gp.quicksum(270*ti[s,k]for k in K)*lengths[t]/60)
  for w in S:
   prev=.4*bat[s]
   for t in L:
    g=m.addVar(obj=x['tariff_microEUR_kWh'][stops[t]//60]/3e6)
    solar=x['solar_J_cm2_tenths'][w][stops[t]//10]*.85/600*pv[s]*lengths[t]/60
    e=m.addVar();m.addConstr(e<=.8*bat[s])
    m.addConstr(e>=prev-.5*bat[s]*lengths[t]/60/.95)
    m.addConstr(e<=prev+.5*bat[s]*lengths[t]/60*.95)
    m.addConstr(e<=prev+(g+solar-use[t])/.95)
    m.addConstr(e<=prev+(g+solar-use[t])*.95)
    prev=e
   m.addConstr(prev>=.4*bat[s])
 m.write("bound.lp.gz")
 m.optimize()
 Path('global_lower.json').write_text(json.dumps(dict(obj_bound=m.ObjBound,status=m.Status,nodes=m.NodeCount,variables=m.NumVars,rows=m.NumConstrs,model_sha256='cc0127f04456ee94a7e5439f34bbf832fdfddfd0dc67784b60baca825eaf518b',input_sha256='5f2327b2a72f5023dca8737cc294ca4e5765ad029ea25a0eb58c090c82ac3688'),indent=2))
 print('result',m.Status,m.ObjBound,m.SolCount,flush=True)
 if m.SolCount:
  path={i:j for i,j in arcs if z[i,j].X>.5}
  starts=[i for i in I if start[i].X>.5];routes=[]
  for a in starts:
   row=[a]
   while row[-1] in path:row.append(path[row[-1]])
   routes.append(row)
  out=dict(lb=m.ObjBound,ub=m.ObjVal,routes=routes,chargers=[[v.X for k in K if (v:=ti[s,k])is not None]for s in S],pv=[v.X for v in pv.values()],bat=[v.X for v in bat.values()],profile=[[i,t,b,r.X]for(i,t,b),r in idle.items()if r.X>1e-6])
  print({k:v for k,v in out.items()if k!='profile'},flush=True)
  Path(f'event173_{index}.json').write_text(json.dumps(out,default=int))
if __name__=='__main__':solve(int(sys.argv[1]),int(sys.argv[2]))
