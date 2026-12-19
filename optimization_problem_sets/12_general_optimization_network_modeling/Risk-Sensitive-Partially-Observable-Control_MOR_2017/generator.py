import random
import numpy as np
import json
from pathlib import Path
from fractions import Fraction as F
BASE=Path(__file__).resolve().parent
def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)

import zipfile
def sample(seed,scale):
    i={'small':1,'medium':4,'large':8}[scale]+slot(seed,scale)
    name=f'I{i:03d}'
    with zipfile.ZipFile(BASE/'instance_generator/seed_inputs.zip') as z:
        return json.loads(z.read(name+'.json')), name, {'small':100,'medium':10000,'large':1000000}[scale]
from fractions import Fraction as F
from math import lcm
import numpy as np
def frac(z):return F(z["numerator"],z["denominator"])
def make_instance(base,instance_id,seed,target):
    p=base["parameters"];X=p["observable_states"];Y=p["hidden_states"];legal=p["feasible_actions"]
    prior=[frac(p["initial_hidden_prior"][y]) for y in Y]
    A=[legal[x] for x in X];c=[];K=[];bias=1+seed%7
    for i,x in enumerate(X):
        c.append([[frac(p["stage_cost"][x][a][y])+F(bias*((i+j+z)%3),128) for z,y in enumerate(Y)] for j,a in enumerate(A[i])])
        K.append([[[[frac(p["transition_density"][x][a][y][xp][yp]) for yp in Y] for y in Y] for xp in X] for a in A[i]])
    D=lcm(*(v.denominator for v in prior));C=lcm(*(v.denominator for row in c for a in row for v in a))
    E=lcm(*(v.denominator for row in K for a in row for q in a for y in q for v in y))
    c=[[[int(v*C) for v in a] for a in r] for r in c]
    K=[[[[[int(v*E) for v in y] for y in q] for q in a] for a in r] for r in K]
    for r in K:
        for a in r:
            assert all(sum(sum(q[s]) for q in a)==E for s in range(len(Y))) and all(v>0 for q in a for y in q for v in y)
    root=X.index(p["initial_observation"]);level=[int(i==root) for i in range(len(X))]
    nr=nv=T=0
    while nr<target:
        nr+=sum(level);out=sum(n*len(acts) for n,acts in zip(level,A));nv+=out;T+=1;level=[out]*len(X)
    return dict(id=instance_id,seed=seed,target=target,T=T,variables=nv,constraints=nr,c=c,K=K,A=A,root=root,
                mu=[int(v*D) for v in prior],mass_den=D,cost_den=C,kernel_den=E,beta=str(frac(p["discount_factor"])))

def generate(seed, scale="large"):
    base,name,target=sample(seed,scale)
    p=base['parameters']
    rng=np.random.default_rng(seed)
    label=f'{scale}_{slot(seed,scale)+1:02}'
    d=make_instance(base,label,seed,target)
    d['objective']='Infinite discounted accumulated cost, squared utility'
    d['diagnostic_depth']=d.pop('T')
    d['diagnostic_variables']=d.pop('variables')
    d['diagnostic_rows']=d.pop('constraints')
    b=F(d['beta'])
    M=F(max(v for r in d['c'] for row in r for v in row),d['cost_den'])
    # For 0 <= stage cost <= M the remaining discounted sum is bounded by L * beta**T.
    L=M/(1-b)
    d['squared_tail_bound']=str(2*L*L*b**d['diagnostic_depth'])
    return d,{}


PROBLEM = "P0541"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])
