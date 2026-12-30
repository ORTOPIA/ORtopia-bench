from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0190-CityArtery-Intersection'
ANSWER=PROJECT/'solutions'/'real'/'P0190-CityArtery-Intersection'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0190'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

"""Re-solve the traffic model after recovering directional labels. Preserve all 98 vehicles."""
from pathlib import Path as P
import json,sys,hashlib,math,importlib.util
import gurobipy as gp
from gurobipy import GRB
def rd(p):return json.loads(P(p).read_bytes())
def wr(p,x):P(p).write_text(json.dumps(x,indent=1,ensure_ascii=False))
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
src=PROJECT/'feasibility_checker';ip=INPUT
x=rd(ip);old=rd(RESULT);L=x['vehicles'];N=len(L);I=range(N)
assert N==98 and sha(ip)==old['instance_sha256']
s=importlib.util.spec_from_file_location('checker',src/'empirical.py');ch=importlib.util.module_from_spec(s);s.loader.exec_module(ch)
z=ch._replay_math1(x,x['params'],L,N)
oldval=ch.check('P0190',INPUT,RESULT,P('.'))
assert oldval['passed']
m=gp.Model();m.Params.Threads=1;m.Params.MIPGap=0;m.Params.TimeLimit=180;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-9
ops=z['opts'];m.Params.Seed=190
phase=z['phase'];theta=m.addVars(range(1,9),lb=6,ub=100);cycle=m.addVar(lb=0,ub=400)
red={};green={};t=m.addVars(I,lb=0,ub=11000);a=m.addVars(I,vtype=GRB.BINARY)
lane={(i,j):m.addVar(vtype=GRB.BINARY)for i in I for j in ops[i]}
m.addConstr(theta[1]+theta[2]==theta[5]+theta[6])
m.addConstr(theta[3]+theta[4]==theta[7]+theta[8])
for p in [1,5]:
    m.addConstr(sum(theta[j]for j in range(p,p+4))==cycle)
    green[p]=theta[p]-4-x['elapsed'];m.addConstr(green[p]>=0)
    red[p]=gp.LinExpr()
    for k in range(p+1,p+4):red[k]=green[p]+4+sum(theta[h]for h in range(p+1,k))
for (_,j,_),group in z['gaps'].items():
    m.addConstr(gp.quicksum(lane[i,j] for i in group if (i,j)in lane)<=1)
oldplan=old['decisions']['original']['plan']
for i,r in enumerate(L):
    m.addConstr(sum(lane[i,j]for j in ops[i])==1)
    p=phase[i]
    m.addConstr(t[i]>=float(z['vobs'][i]))
    if z['force'][i]:m.addConstr(a[i]==1)
    for j in ops[i]:
        lane[i,j].Start=int(oldplan['lane'][i]==j)
        earlier=[k for k in I if L[k]['i']==r['i']and L[k]['D']<r['D']and (k,j)in lane]
        for k in earlier:
            m.addConstr(t[i]>=t[k]+1.8-22000*(2-lane[k,j]-lane[i,j]))
        if p in (1,5):
            m.addConstr(t[i]>=green[p]-10000*a[i]);m.addConstr(t[i]<=green[p]+10000*(1-a[i]))
            w=[]
            for k in earlier:
                v=m.addVar(ub=1)
                m.addConstr(v<=lane[k,j]);m.addConstr(v<=1-a[k]);m.addConstr(v>=lane[k,j]-a[k])
                w.append(v)
            diff=green[p]+4+cycle-theta[p]+1.8*sum(w)-t[i]
            m.addConstr(diff<=10000*a[i]+22000*(1-lane[i,j]))
            m.addConstr(diff>=-10000*(1-a[i])-22000*(1-lane[i,j]))
        else:
            m.addConstr(t[i]<=red[p]+theta[p])
            m.addConstr(t[i]>=red[p]+1.8*sum(lane[k,j]for k in earlier if phase[k]not in(1,5))-1000*(1-lane[i,j]))
m.setObjective(sum(t[i]-float(z['ff'][i]) for i in I)+sum(y*abs(L[i]['j']-j)for (i,j),y in lane.items()))
m.write('restored.lp.gz');m.optimize()
assert m.SolCount
plan=dict(lane=[max(ops[i],key=lambda j:lane[i,j].X)for i in I],alpha=[round(a[i].X) for i in I],t=[t[i].X for i in I],cycle=cycle.X,theta=[theta[p].X for p in range(1,9)],red=[red[p].getValue()for p in range(1,9)],beta=[int(p not in(1,5))for p in phase])
from fractions import Fraction
unit=5600
for key in ['theta','red','t']:
    assert max(abs(v*unit-round(v*unit)) for v in plan[key])<1e-4
    plan[key]=[round(v*unit)for v in plan[key]]
plan['cycle']=round(plan['cycle']*unit)
def rational(q):
    tm=[Fraction(v,unit)for v in q['t']];j=q['lane'];a=q['alpha'];beta=q['beta']
    T=[0]+[Fraction(v,unit)for v in q['theta']];red=[0]+[Fraction(v,unit)for v in q['red']]
    cy=Fraction(q['cycle'],unit);h=Fraction(9,5);M=z['M']
    assert all(6<=t<=100 for t in T[1:])
    assert cy==sum(T[1:5])==sum(T[5:])and T[1]+T[2]==T[5]+T[6]
    assert z['possible'](j,'original')and all(j[i]in z['opts'][i]for i in I)
    for k in (1,5):
        assert red[k]==0 and T[k]-4-x['elapsed']>=0
        for p in range(k+1,k+4):assert red[p]==sum(T[k:p])-x['elapsed']
    for i,r in enumerate(L):
        p=phase[i];lead=[b for b in I if L[b]['i']==r['i']and L[b]['D']<r['D']and j[b]==j[i]]
        assert all(tm[i]>=tm[b]+h for b in lead) and tm[i]>=z['vobs'][i]
        assert not z['force'][i] or a[i]
        if p in (1,5):
            g=T[p]-4-x['elapsed'];dis=h*sum(1-a[b]for b in lead)
            assert -M*a[i]<=tm[i]-g<=M*(1-a[i])
            assert -M*(1-a[i])<=g+4+cy-T[p]+dis-tm[i]<=M*a[i]
        else:
            assert red[p]+h*sum(beta[b]for b in lead)<=tm[i]<=red[p]+T[p]
    return sum(tm[i]-z['ff'][i]+abs(j[i]-L[i]['j'])for i in I)
exact=rational(plan)
packet=dict(problem_id='P0190',instance_id=old['instance_id'],instance_sha256=sha(ip),decisions=dict(original=dict(units=unit,plan=plan)))
wr('solution.json',packet);check=ch.check('P0190',ip,P('solution.json'),P('.'));print(check)
assert check['passed'] and abs(check['value']-m.ObjVal)<1e-6
lower=m.ObjBound;upper=float(exact)
