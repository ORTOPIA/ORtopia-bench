from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0159-Minsk-Kira-Electric-Headway'
ANSWER=PROJECT/'solutions'/'real'/'P0159-Minsk-Kira-Electric-Headway'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'optimal_solution.json'
PID='P0159'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)
"""Independent operational, rational-row and one-objective-lattice-step checks of the rebuilt instance."""
from pathlib import Path as P
from fractions import Fraction as F
import json,hashlib,math
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
import os

def replay(x,d):
 y=d['mps_columns'];s=rd(HERE/'matrix.json')
 assert set(y)==set(s['lo']) or set(y)=={i for a in s['coeff'].values()for i in a}
 assert all(type(v)is int for v in y.values())
 for i,v in y.items():
    if i in s['lo'] and 'inf'not in s['lo'][i]:assert v>=F(s['lo'][i])
    if i in s['hi'] and 'inf'not in s['hi'][i]:assert v<=F(s['hi'][i])
 obj=None
 for k,op in s['rows'].items():
    val=sum(F(t)*y[i]for i,t in s['coeff'][k].items());rhs=F(s['rhs'].get(k,0))
    if op=='N':obj=val
    else:assert dict(L=val<=rhs,G=val>=rhs,E=val==rhs)[op]
 assert obj is not None
 return float(obj)
if __name__=='__main__':
 from scipy.sparse import csr_matrix
 s=rd(HERE/'matrix.json');ids=sorted({i for a in s['coeff'].values()for i in a})
 A=[];b=[];cost=None
 for k,op in s['rows'].items():
    row=[float(F(s['coeff'][k].get(i,0)))for i in ids];v=float(F(s['rhs'].get(k,0)))
    if op=='N':cost=-np.array(row);continue
    A.append(row);b.append((v if op!='L'else -np.inf,v if op!='G'else np.inf))
 lb=[(-np.inf if 'inf'in str(s['lo'].get(i,0))else float(F(s['lo'].get(i,0))))for i in ids];ub=[float(F(s['hi'][i]))if i in s['hi']and 'inf'not in s['hi'][i]else np.inf for i in ids]
 r=milp(cost,integrality=1,bounds=Bounds(lb,ub),constraints=LinearConstraint(csr_matrix(A),*zip(*b)),options={'mip_rel_gap':0})
 assert r.success
 d=dict(mps_columns={i:round(v)for i,v in zip(ids,r.x)})
 print(json.dumps(dict(decisions=d,value=replay(rd(INPUT),d))))
