"""P0112 large. Full original-objective simulator and unmodified checker invocation."""
from pathlib import Path
import hashlib, json, os, subprocess, sys
for key in ['NUMBA_NUM_THREADS','OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','BLIS_NUM_THREADS','NUMEXPR_NUM_THREADS','MKL_NUM_THREADS']:
    os.environ[key]='1'
import numpy as np

HERE=Path(__file__).resolve().parent
META=json.loads((HERE.parents[2]/'tasks.json').read_text(encoding='utf-8-sig'))['P0112-large']
SOURCE=Path(META['source'])
CHECK=Path(META['checker'])
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
hashes={name:sha(SOURCE/name) for name in ['instance.json','data.npz']}
assert list(hashes.values())==META['hashes']
with np.load(SOURCE/'data.npz',allow_pickle=False) as arr:
    z={k:v.tolist() for k,v in arr.items()}
C=z['cost'];T=z['travel'];P=z['pickup'];D=z['delivery'];Q=z['quantity']
O=z['origin'];E=z['terminal'];U=z['capacity']
K=len(O);R=len(P);N=len(C)

def parse_state(state):
    routes=state['routes']
    plans=state['plans']
    assert len(routes)==K and len(plans)==R
    tv=[[0]*N for _ in range(K)]
    dwell=[[0]*N for _ in range(K)]
    tp=[[0]*N for _ in range(R)]
    arc=[]
    bus_cost=0
    for k,nodes in enumerate(routes):
        assert len(nodes)==len(set(nodes)) and nodes[0]==O[k] and nodes[-1]==E[k]
        for i,j in zip(nodes,nodes[1:]):
            assert 0<=i<N and 0<=j<N
            arc.append((k,i,j))
            bus_cost+=2*C[i][j]
    xf=[[set() for i in range(N)] for k in range(K)]
    seat=[[0]*N for k in range(K)]
    rides=[]
    ride_cost=0
    transfers=0
    for r,plan in enumerate(plans):
        assert len(plan)>0 and len(plan)%2==1
        seen={P[r]}
        i=P[r]
        for u in range(0,len(plan),2):
            k=plan[u]
            j=plan[u+1] if u+1<len(plan) else D[r]
            assert 0<=k<K
            a=routes[k].index(i)
            b=routes[k].index(j)
            assert a<b<len(routes[k])-1
            if u:
                prev=plan[u-2]
                assert prev!=k
                xf[k][i].add(prev);xf[prev][i].add(k)
                transfers+=1
            for stop in routes[k][a+1:b+1]:
                assert stop not in seen
                seen.add(stop)
                seat[k][i]+=Q[r]
                assert seat[k][i]<=U[k]
                rides.append((r,k,i,stop))
                ride_cost+=Q[r]*C[i][stop]
                i=stop
        assert i==D[r]
    # Earliest departures need cover every participating vehicle's arrival at
    # that stop. For a fixed assignment the terminal times determine total dwell.
    for _ in range(len(arc)+1):
        changed=False
        for k,i,j in arc:
            dep=tv[k][i]
            for other in xf[k][i]:dep=max(dep,tv[other][i])
            if dep+T[i][j]>tv[k][j]:
                tv[k][j]=dep+T[i][j]
                changed=True
        # At a transfer a later stop can also force a delay upstream.
        # A non-transfer has zero dwell, hence equality of both differences.
        for k,i,j in reversed(arc):
            needed=tv[k][j]-T[i][j]-(40 if xf[k][i] else 0)
            if needed>tv[k][i]:
                if i==O[k]:raise ValueError('Start cannot be delayed')
                tv[k][i]=needed
                changed=True
        if not changed:break
    else:raise ValueError('Cyclic transfer precedence')
    for k,i,j in arc:
        dwell[k][i]=tv[k][j]-tv[k][i]-T[i][j]
        assert 0<=dwell[k][i]<=40 and (not dwell[k][i] or xf[k][i])
    wait_cost=0
    for r in range(R):
        start=plans[r][0]
        tp[r][P[r]]=tv[start][P[r]]
        wait_cost+=3*Q[r]*tp[r][P[r]]
    for r,k,i,j in rides:
        assert tp[r][i]<=tv[k][i]+dwell[k][i]
        tp[r][j]=tv[k][j]
        assert tp[r][j]>=tp[r][i]+T[i][j]
    dwell_cost=2*sum(map(sum,dwell))
    score=bus_cost+wait_cost+ride_cost+dwell_cost
    diag=dict(objective=score,vehicle_cost=bus_cost,passenger_ride_cost=ride_cost,passenger_pickup_cost=wait_cost,
              two_or_more_transfers=sum(len(x)>3 for x in plans),direct_requests=sum(len(x)==1 for x in plans),
              dwell_cost=dwell_cost,synchronized_transfers=transfers,peak_load=max(map(max,seat)),max_dwell=max(map(max,dwell)))
    solution=dict(decisions=dict(bus_arcs=list(zip(*arc)),rides=list(zip(*rides)),vehicle_time=tv,
                                 passenger_time=tp,dwell=dwell,integer_error=[0]))
    return solution,diag

def official(path):
    args=[sys.executable,'-B',str(CHECK),'--scale','large','--official-dir',str(SOURCE),'--strict','--solution',str(path)]
    env=os.environ.copy()
    env.update(TEMP=str(HERE),TMP=str(HERE),PYTHONDONTWRITEBYTECODE='1')
    proc=subprocess.run(args,cwd=HERE,env=env,capture_output=True,text=True,encoding='utf-8',timeout=90)
    if proc.returncode:raise RuntimeError((proc.returncode,proc.stderr,proc.stdout))
    report=json.loads(proc.stdout)
    assert report['passed'] and report['strict'] and report['instance_sha256']==hashes['instance.json']
    return report

def save(state,method):
    solution,diag=parse_state(state)
    score=diag['objective']
    folder=HERE/str(score)
    if (folder/'plan.json').exists() and json.loads((folder/'plan.json').read_text())!=state:
        suffix=hashlib.sha256(json.dumps(state).encode()).hexdigest()[:8]
        folder=HERE/(str(score)+'_'+suffix)
    folder.mkdir(exist_ok=True)
    (folder/'plan.json').write_text(json.dumps(state),encoding='utf-8')
    (folder/'candidate.json').write_text(json.dumps(solution),encoding='utf-8')
    checked=official(folder/'candidate.json')
    assert checked['objective']==score
    return score
