"""Solve the complete D-ALP through its finite, dominance-exact LP and certify its basis."""
import gzip
import itertools
import json
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.optimize import linprog

root = Path(__file__).resolve().parent
ins = json.loads((root/"instance.json").read_text(),parse_float=F)
def dump(name,obj):
    (root/name).write_text(json.dumps(obj,indent=2)+"\n")
pmf=ins["visit_count_pmf"][0]
stay=[sum(pmf[j:])/sum(pmf[j-1:]) for j in range(2,5)]
mean_visits=sum(i*p for i,p in enumerate(pmf))
arr=sum(i*p for i,p in enumerate(ins["arrival_laws"][0][0]["probabilities"]))
g=ins["gamma"]
rhs=[1]+[ins["epsilon"]]*4+[arr]
hours=ins["service_time"][0]
costs=ins["weights"]
rejection=costs["rejection"]*mean_visits*hours
diversion=costs["diversion"]*hours
trip=sum(ins["travel_time"][0])+sum(ins["travel_time"][1])
caps=ins["x_max"][0][0][0]+[ins["y_max"][0][0]]
rows=[]
candidates=[]
for s in itertools.product(*(range(1+v) for v in caps)):
    x0,x1,x2,x3,y=s
    for now in range(y+1):
        for later in range(y-now+1):
            rej=y-now-later
            visits=sum(s[:4])+now
            options=[]
            for z in range(visits+1):
                q=trip if visits>z else F(0)
                u=max(0,(visits-z)*hours+q-ins["shift_length"])
                if u<=ins["overtime_limit"]:
                    c=rej*rejection+z*diversion+u*costs["overtime"]+q*costs["travel"]
                    options.append((c,z,u,q))
            cost,z,u,q=min(options)
            nxt=(later,(x0+now)*stay[0],x1*stay[1],x2*stay[2])
            col=[1-g]+[s[j]-g*nxt[j] for j in range(4)]+[y-g*arr]
            rows.append((col,cost))
            candidates.append((s,(now,later,rej,z,u,q)))
mat=np.array([row for row,c in rows],dtype=float).T
obj=np.array([float(c) for row,c in rows])
res=linprog(obj,A_eq=mat[:1],b_eq=rhs[:1],A_ub=-mat[1:],b_ub=-np.array(rhs[1:],dtype=float),
            bounds=(0,None),method="highs-ds",options={"time_limit":120})
if not res.success:
    raise RuntimeError(res.message)
num_dual=np.r_[res.eqlin.marginals,-res.ineqlin.marginals]
support=np.flatnonzero(res.x>1e-8).tolist()
def exact_solution(equations,dimension):
    vectors=[]; values=[]
    for vec,val in equations:
        if len(vectors)==dimension:
            break
        new=vectors+[list(vec)]
        if sp.Matrix(new).rank()>len(vectors):
            vectors=new;values.append(val)
    if len(vectors)!=dimension:
        raise ValueError("No full-rank rational certificate")
    return [F(int(x.p),int(x.q)) for x in sp.Matrix(vectors).inv()*sp.Matrix(values)]
unit=np.eye(6,dtype=int).tolist()
dual_eq=[(rows[j][0],rows[j][1]) for j in support]
dual_eq.extend((unit[i],0) for i in range(1,6) if abs(num_dual[i])<1e-8)
dual_eq.extend(rows[j] for j in np.flatnonzero(abs(obj-num_dual@mat)<1e-8))
prices=exact_solution(dual_eq,6)
binding=[0]+[i for i in range(1,6) if abs(mat[i]@res.x-float(rhs[i]))<1e-7]
mass=exact_solution([([rows[j][0][i] for j in support],rhs[i]) for i in binding],len(support))
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
assert all(p>=0 for p in prices[1:]) and all(x>0 for x in mass)
assert all(dot(prices,a)<=c for a,c in rows)
moments=[sum(rows[j][0][i]*b for j,b in zip(support,mass)) for i in range(6)]
assert moments[0]==rhs[0] and all(m>=b for m,b in zip(moments[1:],rhs[1:]))
opt=sum(rows[j][1]*b for j,b in zip(support,mass))
assert opt==dot(prices,rhs)
def serialize(a):
    return [int(v) if F(v).denominator==1 else str(v) for v in a]
responses={}
for j,((a,c),(s,action)) in enumerate(zip(rows,candidates)):
    # Current-state terms cancel in the greedy comparison of c + gamma E[v(s')].
    score=c-dot(a,prices)
    val=(score,action)
    if s not in responses or val<responses[s]:
        responses[s]=val
policy=[[list(s),serialize(a)] for s,(_,a) in sorted(responses.items())]
(root/"greedy_policy.json.gz").write_bytes(gzip.compress(json.dumps(policy,separators=(",",":")).encode(),mtime=0))
sol=dict(status="exact optimum of full D-ALP and full greedy action table",objective=str(opt),
    lower_bound=str(dot(prices,rhs)),prices=list(map(str,prices)),structural_zero_prices=[0]*4,
    price_layout=["eta","day1_prev0","day1_prev1","day1_prev2","day1_prev3","arrival"],
    support=[dict(state=list(candidates[j][0]),action=serialize(candidates[j][1]),mass=str(b)) for j,b in zip(support,mass)],
    action_layout=["first_today","first_tomorrow","rejected","diverted","overtime_hours","travel_hours"],
    state_layout=["first_due","second_due","third_due","fourth_due","new_referrals"],
    reduced_columns=len(rows),reduced_rows=6,original_rows=10,states=len(policy),
    example_action=serialize(responses[(1,2,0,0,2)][1]),underlying_MDP_optimality_claim=False)
dump("solution.json",sol)
print("LP objective",opt,"states",len(policy),"columns",len(rows),"support",len(support),"prices",prices)
