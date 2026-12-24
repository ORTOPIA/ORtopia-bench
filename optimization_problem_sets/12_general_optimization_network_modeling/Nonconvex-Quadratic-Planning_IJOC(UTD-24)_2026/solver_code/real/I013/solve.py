"""Anchored parametric two-terminal cuts with exact rescoring on the native graph."""
from pathlib import Path
import importlib.util
import json
import sys

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

def load(path):
    s = importlib.util.spec_from_file_location("native", path)
    module = importlib.util.module_from_spec(s); s.loader.exec_module(module)
    return module

def main(problem,target,trials):
    import gzip,time,os,native as base
    from scipy.sparse.csgraph import connected_components
    inst=json.loads(Path('instance.json').read_bytes())
    path=Path('ca-AstroPh.txt.gz')
    assert base.sha256(path)==inst['source_sha256']
    ids={v:i for i,v in enumerate(inst['vertex_ids'])}
    n=len(ids);m=inst['edges']
    with gzip.open(path,'rt') as f:
        ed={tuple(sorted(ids[int(y)] for y in s.split())) for s in f if s.strip() and not s.startswith('#')}
    assert len(ed)==m
    deg=np.bincount(np.array(list(ed),np.int32).ravel(),minlength=n).astype(np.int64)
    assert deg.tolist()==inst['degrees']
    edges=np.array(sorted((i,j)for i,j in ed if i!=j),np.int32)
    a,b=edges.T
    count,labels=connected_components(csr_matrix((np.ones(len(a)),(a,b)),shape=(n,n)),directed=False)
    comps=[np.flatnonzero(labels==k) for k in range(count)]
    priorfile=Path('start.json')
    prior=json.loads(priorfile.read_bytes())
    largest = max(comps,key=len)
    giant = np.isin(np.arange(n),largest)
    x = np.array(prior["x"],np.int8)
    a,b = edges.T
    scale=512
    rng = np.random.default_rng(19720261221)
    unit=base.Level(np.arange(n),deg,edges,m)
    value = prior["objective"]
    moves=[]
    warm_hash=None
    cv=int(deg@x);ccut=int(np.count_nonzero(x[a]!=x[b]))
    assert len(x)==n and ((x==0)|(x==1)).all() and value==cv*(cv-2*m)+2*m*ccut
    target.write_text(json.dumps(dict(x=x.tolist(),objective=value,cut=ccut,volume=cv)))

    import gurobipy as gp
    from collections import defaultdict
    from collections import deque
    # Reproduce the best prior valid assignment if available.
    last=Path(os.environ['OR_ROOT'])/'runs/P0197-real_1/result.json'
    if last.is_file():
        r=json.loads(last.read_bytes())
        if r['instance_sha256']==base.sha256(Path('instance.json')):
            h=Path(r['decisions']['artifact'])
            assert base.sha256(h)==r['decisions']['sha256']
            seed=np.array(json.loads(h.read_bytes())['x'],dtype=np.int8)
            vol=int(deg@seed);cut=int(np.sum(seed[a]!=seed[b]))
            cst=vol*(vol-2*m)+2*m*cut
            if cst<value:x,value=seed,cst
    def keep():
        vol=int(deg@x);cut=int(np.sum(x[a]!=x[b]))
        assert value==vol*(vol-2*m)+2*m*cut
        tmp=target.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(x=x.tolist(),objective=value,volume=vol,cut=cut)))
        tmp.replace(target)
    keep()
    neighbors=[[]for _ in range(n)]
    for i,j in edges:neighbors[i].append(int(j));neighbors[j].append(int(i))
    rng=np.random.default_rng(21976)
    with gp.Env(empty=True)as env:
        env.setParam('OutputFlag',0);env.start()
        for iteration in range(230):
            left=float(os.environ['DEADLINE'])-time.time()-15
            if left<4:break
            ind=np.flatnonzero(x[a]!=x[b]);j=int(rng.choice(ind))
            order=deque([int(a[j]),int(b[j])]);selected=set()
            while order and len(selected)<(220 if iteration%2 else 500):
                i=order.popleft()
                if i in selected:continue
                selected.add(i)
                z=neighbors[i][:];rng.shuffle(z);z.sort(key=lambda v:x[i]==x[v])
                order.extend(z[:32])
            with gp.Model(env=env)as g:
                g.Params.TimeLimit=min(left,36)
                y=g.addVars(sorted(selected),vtype='B')
                v0=int(deg@x)-sum(int(deg[i])*int(x[i])for i in selected)
                volume=g.addVar(lb=-m,ub=m)
                g.addConstr(volume==v0-m+gp.quicksum(int(deg[i])*y[i]for i in selected))
                crossing=gp.LinExpr()
                for i in selected:
                    y[i].Start=int(x[i])
                    for h in neighbors[i]:
                        if h in selected:
                            if i>=h:continue
                            u=g.addVar(lb=0.,ub=1.);g.addConstr(u>=y[i]-y[h]);g.addConstr(u>=y[h]-y[i]);crossing+=u
                        else:crossing+=1-y[i] if x[h]else y[i]
                g.setObjective(volume*volume+2*m*crossing)
                g.optimize()
                if g.SolCount:
                    trial=x.copy()
                    for i in selected:trial[i]=round(y[i].X)
                    sc,trial,_=unit.optimize(trial,rng)
                    if sc<value:x=trial;value=int(sc);keep()
                # Only full-graph rescoring is admissible. No subproblem bound is returned.
main(Path.cwd(),Path('solution.json'),230)
