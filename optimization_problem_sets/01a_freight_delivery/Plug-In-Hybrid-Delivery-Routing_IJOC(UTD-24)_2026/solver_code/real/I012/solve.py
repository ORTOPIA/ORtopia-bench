"""Enumerate all routes below a certified reduced-cost threshold, then bound partitions."""
from pathlib import Path
import subprocess, json, sys
d=Path(__file__).resolve().parent
def read(n):return json.loads((d/n).read_bytes())
j=read('instance.json');c=read('cuts-0.json');n=j['N']
A={(a['i'],a['j']%(n+1)):a for a in j['edges']}
pi=c['customer_prices_j'];reb=c['terminal_rebates_j'];w=c['cut_prices_j']
assert len(pi)==len(reb)==n and c['service_seconds']==0
data=[f"{n} {j['Q_cm3']} 0 300 50000"]
for i,z in enumerate(j['nodes'][:-1]):
    data.append(' '.join(map(str,[z['volume_cm3'],*z['window_s'],pi[i-1] if i else 0])))
for u in range(n+1):
    for v in range(n+1):
        if u==v: data.append('0 0');continue
        edge=A[u,v]
        data.append(f"{edge['time_s']} {edge['energy_j']-(reb[u-1] if v==0 else 0)}")
data.append(str(len(w)))
data.extend(' '.join(map(str,[*group,price])) for group,price in zip(c['triples'],w))
for vec in [c['first_customer_bounds_j'],reb]:
    data.append(' '.join(map(str,vec)))
payload=('\n'.join(data)+'\n').encode()
subprocess.run(['c++','-O3','-std=c++17','wide.cpp','-o','wide'],cwd=d,check=True)
runs=[]
for slack,limit in [(20_000_000,60),(65_000_000,90)]:
    tmp=d/'routes.partial'
    with tmp.open('wb') as f:
        try:
            trial=subprocess.run([str(d/'wide'),str(slack),'250000'],input=payload,stdout=f,timeout=limit)
            rc=trial.returncode
        except subprocess.TimeoutExpired:
            rc=124
    runs.append(dict(threshold=slack,returncode=rc))
    (d/'trials.json').write_text(json.dumps(runs)+'\n')
    print('route filter',slack,rc,flush=True)
    if rc==0:
        tmp.replace(d/'wide-routes.txt')
        (d/'wide-run.json').write_text(json.dumps(dict(slack=slack,complete_enumeration=True))+'\n')
if (d/'wide-run.json').exists():
    subprocess.run([sys.executable,'-B','final-branch.py'],cwd=d,check=True)
