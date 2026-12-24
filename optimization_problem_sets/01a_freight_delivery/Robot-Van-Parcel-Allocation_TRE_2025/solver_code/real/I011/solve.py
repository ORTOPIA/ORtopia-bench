"""Exact dynamic programming over disjoint eligible groups; cost comparison uses integer SEK."""
from functools import cache
from pathlib import Path
import json
root=Path(__file__).resolve().parent
j=json.loads((root/'instance.json').read_bytes())
jobs,p=j['jobs'],j['params']
pairs={tuple(v) for v in j['conflicts']}
N=len(jobs)
front={0:(0,())}
for zone in j['zones']:
    ids=[i for i,v in enumerate(jobs) if v['zone']==zone and not v['oversize']]
    neighbors=[]
    for i in ids:
        neighbors.append(sum(1<<k for k,t in enumerate(ids) if t!=i and tuple(sorted((i,t))) not in pairs))
    def groups(candidates,chosen):
        yield chosen
        if chosen.bit_count()>=p['robot_capacity']:return
        while candidates:
            bit=candidates & -candidates
            candidates ^= bit
            yield from groups(candidates & neighbors[bit.bit_length()-1],chosen|bit)
    @cache
    def best(mask):
        if not mask:return {0:(0,())}
        bit=mask & -mask
        ans=best(mask^bit).copy()
        for group in groups((mask^bit)&neighbors[bit.bit_length()-1],bit):
            members=tuple(ids[k] for k in range(len(ids)) if (group>>k)&1)
            for nr,(served,gs) in best(mask^group).items():
                nr+=1
                if nr<=p['robots_per_zone'] and (nr not in ans or ans[nr][0]<served+len(members)):
                    ans[nr]=(served+len(members),gs+((zone,members),))
        return ans
    local=best((1<<len(ids))-1)
    comb={}
    for a,(n,g) in front.items():
        for b,(m,h) in local.items():
            if a+b not in comb or n+m>comb[a+b][0]:comb[a+b]=(n+m,g+h)
    front=comb
    best.cache_clear()
def price(r,s):
    vans=max(1,(N-s+r+p['van_capacity']-1)//p['van_capacity'])
    return ((N-s)*p['cost_van_parcel']+s*p['cost_robot_parcel']+r*(p['fixed_robot']+p['cost_van_parcel'])+vans*p['fixed_van'],vans)
cost,vans,chosen_r=min((*price(r,s),r) for r,(s,_) in front.items())
served,groups=front[chosen_r]
activation={}
assigned=set()
for z,g in groups:
    activation.setdefault(z,[]).append(list(g))
    assigned.update(g)
out={'problem_id':'P0347','instance_id':'I011','objective':cost,'vans':vans,'robots_by_zone':activation,'truck_job_indices':sorted(set(range(N))-assigned),'robot_jobs':served,'used_robots':chosen_r,'all_truck_cost':price(0,0)[0],'cost_unit':'scenario SEK per delivery day','optimality_scope':'global over the native model for the stated calibrated inputs'}
(root/'solution.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(cost,vans,chosen_r,served)
