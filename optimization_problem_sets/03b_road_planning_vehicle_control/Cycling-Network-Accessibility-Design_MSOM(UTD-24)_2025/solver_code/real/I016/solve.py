"""Construct the native DA cohort, select projects and route every OD, under the common solver timer."""
from pathlib import Path
import gzip,hashlib,json,os,subprocess,sys
from collections import Counter,defaultdict
d=Path(__file__).resolve().parent;sys.path.insert(0,str(d.parent/'shared-tools/highs-cp312'))
import highspy
T=10**15; DEN=1000*T
nodes=[tuple(map(int,v.split())) for v in (d/'vertices.tsv').open()]
arcs=[tuple(map(int,v.split())) for v in (d/'arcs.tsv').open()]
cost=Counter()
for u,v,t,p in arcs:
    if p>=0:cost[p]+=t
def save(n,obj):(d/n).write_text(json.dumps(obj,sort_keys=True,indent=2)+'\n')
def value(t):return min(1000*T-t,14580*T-486*t)
def run_routes(mode,name):
    with (d/name).open('wb') as raw,gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0) as target:
        with subprocess.Popen([str(d/'routes'),mode],cwd=d,stdout=subprocess.PIPE) as child:
            while chunk:=child.stdout.read(512*1024):target.write(chunk)
            assert child.wait()==0
with (d/'od.tsv').open('wb') as f:subprocess.run([str(d/'routes'),'cohort'],cwd=d,stdout=f,check=True)
run_routes('solve','allopen.tsv.gz')
run_routes('baseline','baseline.tsv.gz')
with gzip.open(d/'baseline.tsv.gz','rt') as f:old={tuple(map(int,l.split()[:2])):int(l.split()[2]) for l in f}
baseline=sum(value(t)*nodes[z][2] for (s,z),t in old.items())
groups=Counter();orig=set();des=set();pairs=0
with gzip.open(d/'allopen.tsv.gz','rt') as f:
    for x in f:
        s,z,t,route=x.strip().split('\t');s,z,t=int(s),int(z),int(t)
        assert route!='-';req=frozenset(arcs[int(a)][3] for a in route.split(',') if arcs[int(a)][3]>=0);assert req
        assert old[s,z]>t and old[s,z]<=30*T and nodes[z][2]>0
        groups[req]+=(value(t)-value(old[s,z]))*nodes[z][2];orig.add(s);des.add(z);pairs+=1
assert pairs and sum(groups.values())>0
h=highspy.Highs();h.silent();h.setOptionValue('threads',1);h.setOptionValue('time_limit',50.)
x={p:h.addBinary() for p in cost}
h.addConstr(sum(cost[p]/T*x[p] for p in x)<=40)
g={}
for req,r in sorted(groups.items(),key=lambda k:sorted(k[0])):
    if r<=0:continue
    g[req]=h.addBinary()
    for p in req:h.addConstr(g[req]<=x[p])
h.maximize(sum(groups[a]/DEN*g[a] for a in g))
assert h.getSolution().value_valid
selected=sorted(p for p in x if h.val(x[p])>0.5);assert sum(cost[p] for p in selected)<=40*T
(d/'selected.txt').write_text(''.join(str(p)+'\n' for p in selected))
run_routes('selected','routes.tsv.gz')
actual=nonzero=realactive=fallback=0
with gzip.open(d/'routes.tsv.gz','rt') as f:
    for l in f:
        s,z,t,route=l.strip().split('\t');actual+=value(int(t))*nodes[int(z)][2]
        if route=='-':fallback+=1
        else:realactive+=1;nonzero+=len(route.split(','))
bound=baseline+sum(groups.values())
N=len(nodes);E=len(arcs);J=len(cost);D=pairs
C=N+J+2
assert actual>0 and actual<=bound
save('instance.json',dict(problem_id='P0429',instance_id='I016',nodes=N,physical_arcs=E,original_projects=J,physical_candidate_arcs=sum(a[3]>=0 for a in arcs),bidirectional_projects=sum(a[3]>=0 for a in arcs)-J,origins=len(orig),destinations=len(des),od=D,physical_flow_variables=E*D,variables=E*D+2*D+J,explicit_linear_rows=2+D*(N+sum(a[3]>=0 for a in arcs)+2),strict_variables_conservative=E*D,strict_rows_conservative=N*D,isolates=0,budget_length_km=10,edge_budget_ticks=40*T,new_signal_budget=0,seconds_per_tick='60/10^15',source_manifest_sha256=hashlib.sha256((d/'sources.json').read_bytes()).hexdigest(),formulation='Objective-equivalent exact projection onto the occupied physical network after eliminating the gates for the two-way projects and the degree-one OD-private bypass terminals. Each OD has a single bypass variable and a value variable.',row_count_policy='2 budgets, N incidences, one individual route upper link for each real upgradable arc, 2 reward inequalities; binary and simple bounds excluded. Conservative counts are only physical flows and physical incidence rows, with no isolated vertices or project/OD auxiliaries.'))
save('solution.json',dict(projects=selected,cost_ticks=sum(cost[p] for p in selected),budget_ticks=40*T,objective_numerator=str(actual),baseline_numerator=str(baseline),improvement_numerator=str(actual-baseline),upper_bound_numerator=str(bound),denominator=str(DEN),number_real_routes=realactive,number_zero_reward_bypasses=fallback,nonzero_physical_flows=nonzero,number_all_open_route_project_sets=len(groups),restricted_master=str(h.getModelStatus()),optimality_proven=actual==bound,certificate='All-open relaxation with per-OD exact shortest paths on the physical graph. Project knapsack selects feasible projects using an initial pool of path requirements. Selected-design routes are recomputed on every available arc.'))
print('pairs',D,'actual',actual,'bound',bound,'nonzero OD',realactive,'selected',len(selected),flush=True)