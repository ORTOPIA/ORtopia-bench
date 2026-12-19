"""Editable, region-specific binary policy logits on the physically reachable queue domain."""
from itertools import product
import math
from types import SimpleNamespace


def regions(N):
    rate=N.case['traffic_flow']
    if rate['entry_rate_per_lane_per_second']<=0 or min(rate['origin_rate_multipliers'])<=0:
        raise ValueError('Positive marked Poisson input is required')
    if N.interval!=10 or max(N.travel)!=2 or min(N.travel)!=2:
        raise ValueError('The reachable-domain proof uses the original two-second one-hop approach')
    for i,e in enumerate(N.edges):
        if N.paths[e['from'],e['to']]!=(i,):raise ValueError('A road is not an admissible shortest single-hop trip')
    caps=[sum(N.capacity[e] for e in edges) for edges in N.ins]
    level=lambda q:int(q>5)+int(q>10)
    domain=[]
    for g in N.groups:
        a,b=sorted(g['intersections'])
        cells=set()
        for qa,qb,previous in product(range(caps[a]+1),range(caps[b]+1),(0,1)):
            loc,second=(a,b) if qa>=qb else (b,a)
            cells.add((level(qa+qb),loc,level(max(qa,qb)),second,level(min(qa,qb)),previous))
        domain.append(sorted(cells))
    return domain


def initialize(N):
    states=regions(N)
    count=[math.prod(len(states[j]) for j in [i,*N.neighbors[i]]) for i in range(N.A)]
    return dict(encoding='reachable_region_actions_v1',local_observations=states,
                key_order='region then nearest-neighbor order, row-major; previous neighbor-action sum implied by the regional observations',
                initial_action_value_differences=[[0]*c for c in count])


class SignalTable(dict):
    def __init__(self,index,values):
        super().__init__()
        self.index=index
        self.vector=values
        if len(values)!=math.prod(map(len,index)) or any(type(v) not in (int,float) or not math.isfinite(v) for v in values):
            raise ValueError('One finite action-value difference is required per reachable region and joint observation')

    def position(self,key):
        if len(key)!=6*len(self.index)+1 or key[-1]!=sum(key[6*j+5] for j in range(1,len(self.index))):
            raise ValueError('Inconsistent prior action count in joint observation')
        p=0
        for j,ix in enumerate(self.index):
            p=p*len(ix)+ix[tuple(key[6*j:6*j+6])]
        return p

    def get(self,key,default=None):
        if key in self:return self[key]
        return [0,self.vector[self.position(key)]]

    def setdefault(self,key,default=None):
        if key not in self:self[key]=self.get(key)
        return self[key]

    def export(self,agent):
        result=list(self.vector)
        for key,(q0,q1) in self.items():result[self.position(key)]=q1-q0
        return dict(agent=agent,values=[],action_value_differences=result,training_states_visited=len(self))


def tables(N,records=None):
    layout=N.case['policy_layout']
    if layout.get('encoding')!='reachable_region_actions_v1':raise ValueError('Unknown explicit signal policy table')
    domain=regions(N)
    if len(layout['local_observations'])!=N.A or any([tuple(k) for k in actual]!=want for actual,want in zip(layout['local_observations'],domain)):
        raise ValueError('Published coordinates differ from the physical original observation domain')
    indices=[{key:k for k,key in enumerate(state)} for state in domain]
    vectors=layout['initial_action_value_differences']
    if len(vectors)!=N.A:raise ValueError('Missing region policy')
    if records is not None:
        if len(records)!=N.A or any(r.get('agent')!=i or r.get('values')!=[] for i,r in enumerate(records)):
            raise ValueError('Submit every region using the explicit action coordinates')
        vectors=[r['action_value_differences'] for r in records]
    return [SignalTable([indices[j] for j in [i,*N.neighbors[i]]],x) for i,x in enumerate(vectors)]


def check_submission(native,special,data,candidate):
    try:
        if not special._finite(candidate):raise ValueError('Candidate contains a nonfinite value')
        explicit={}
        for case,rec in zip(data['experimental_scenarios'],candidate['scenarios'],strict=True):
            explicit[id(case)]=tables(native.Network(case),rec['policy']['policy'])
        def replay(N,unused,*args,**kwargs):
            return native.episode(N,explicit[id(N.case)],*args,**kwargs)
        proxy=SimpleNamespace(Network=native.Network,episode=replay,canonical_hash=native.canonical_hash,summarize=native.summarize)
        report=special._traffic_policy(proxy,data,candidate)
        total=sum(len(t.vector) for group in explicit.values() for t in group)
        obj=sum(v['objective'] for v in candidate['scenarios'])/len(candidate['scenarios'])
        if abs(obj-candidate['objective_value'])>1e-6:raise ValueError('Traffic objective differs from replay')
        return dict(report,explicit_policy_controls_checked=total,objective_recomputed=obj)
    except (special.CandidateMismatch,ValueError,KeyError,IndexError,TypeError,OverflowError) as exc:
        return dict(passed=False,violation=str(exc))
