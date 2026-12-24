"""Select synchronized plans on the original objective and a transfer-count frontier."""
import sys
from waypoints import *
from retime import search

def key(plan):
    diag=parse_state(plan)[1]
    return (diag['objective'],diag['two_or_more_transfers'],diag['synchronized_transfers'])

def main():
    files=list(HERE.glob('simple_*.json')) + list(HERE.glob('plan_*.json')) + list(HERE.glob('*/plan.json'))
    pool={}
    def push(state):
        k=key(state)
        if k not in pool:pool[k]=state
    for path in files:
        plan=json.loads(path.read_text(encoding='utf-8-sig'))
        push(plan)
    base=sorted(pool)
    for k in dict.fromkeys([base[0],min(base,key=lambda x:(x[1],x[0],x[2]))]+base[:3]):
        if '--quick' in sys.argv:break
        mod,val=polish(pool[k])
        push(mod)
        if k==base[0]:
            alt,val=search(mod,retain=False)
            push(alt)
    selected=[]
    for cap in [0,1,2,3,4,99]:
        group=[k for k in pool if k[1]<=cap]
        if not group or min(group) in selected: continue
        selected.append(min(group))
    results=[]
    for k in selected:
        plan=pool[k]
        def match():
            for path in HERE.glob(str(k[0])+'*/plan.json'):
                if json.loads(path.read_text())==plan:return path.parent
        folder=match()
        if folder is None:
            save(plan,'Transfer blocks, multiple stop permutations, joint beam repair, pass-through stations and exact overlap propagation')
            folder=match()
        summary=json.loads((folder/'result.json').read_text())
        check=json.loads((folder/'strict.json').read_text())
        assert check['passed'] and check['strict'] and check['objective']==k[0]
        assert sha(folder/'candidate.json')==summary['candidate_sha256']
        assert k[1]==summary['diagnostics']['two_or_more_transfers']
        results.append({s:summary[s] for s in ['candidate','candidate_sha256','check_report','strict','diagnostics']})
        print(k,folder.name,flush=True)
    (HERE/'alternatives.json').write_text(json.dumps(results,indent=2),encoding='utf8')

if __name__=='__main__':main()

