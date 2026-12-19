"""Input-only generator. Seeded independently of the solver and output files."""
import random

import itertools, math
def market(n,r):
    if not 1<=n<=9:raise ValueError('successors per nonterminal-to-nonterminal transition must be in 1..9')
    actions=[{'price_per_km':list(p),'wage_per_km':list(w)} for p in itertools.product((2.4,2.8,3.3),repeat=3) for w in itertools.product((1.3,1.65),repeat=3)]
    cells=list(itertools.product(range(3),repeat=2)); base=[r.uniform(24,42) for _ in range(3)]
    dist=[r.uniform(2.5,5.8) for _ in range(3)];elastic=[r.uniform(.52,.91) for _ in range(3)]
    states=[];tab={};mid=next(i for i,a in enumerate(actions) if a['price_per_km']==[2.8]*3 and a['wage_per_km']==[1.65]*3)
    witness={f'{h}_{d}_{s}':mid for h in range(12) for d,s in cells}
    for h in range(12):
        for d,s in cells:
            sid=f'{h}_{d}_{s}';demand=[round(a*(.7+.35*d)*(.9+.23*math.sin((h+j)*.54))) for j,a in enumerate(base)]
            capacity=[round(a*(.57+.28*s)) for a in base]
            states.append(dict(id=sid,time=h,open_requests=demand,vacant=capacity,occupied=[round(a*1.7)-c for a,c in zip(base,capacity)],previous_demand=demand.copy()))
            rows=[]
            for a in actions:
                price=a['price_per_km'];wage=a['wage_per_km']
                served=[min(request*math.exp(-el*(pr-2.4)),cap*(.82+.60*(wa-1.3))) for request,el,pr,cap,wa in zip(demand,elastic,price,capacity,wage)]
                revenue=sum(q*z*(p-w) for q,z,p,w in zip(served,dist,price,wage))
                if h==11:nexts=[{'state':'terminal','probability':1.}]
                else:
                    demand_center=max(0,min(2,.75*d+.4*(sum(price)/3-2.4)+.2*math.sin(h)))
                    supply_center=max(0,min(2,.65*s+1.9*(sum(wage)/3-1.3)+.15*math.cos(h)))
                    top=sorted(((math.exp(-((i-demand_center)**2+(j-supply_center)**2)),i,j) for i,j in cells),reverse=True)[:n]
                    mass=sum(w for w,i,j in top);nexts=[{'state':f'{h+1}_{i}_{j}','probability':w/mass} for w,i,j in top]
                rows.append({'reward':revenue,'expected_served':served,'next':nexts})
            tab[sid]=rows
    states.append({'id':'terminal','time':12})
    masses=[r.uniform(.3,1) for _ in cells]
    initial={f'0_{d}_{s}':w/sum(masses) for (d,s),w in zip(cells,masses)}
    md=dict(states=states,actions=actions,transition_reward=tab,initial_distribution=initial,gamma=.97,horizon_hours=12)
    return {'model_data':md}

import numpy as np
ORIGINAL={'horizon_hours':12,'nonterminal_states':108,'terminal_states':1,'actions':216,'policy_probabilities':23328,'state_values':109,'policy_and_value_variables':23437}


def add_shared_reserve(data,rng,capacity):
    if not 1<=capacity<=400:raise ValueError('Reserve must be a positive number of premium trip blocks, up to 400')
    weights=np.array([rng.uniform(.4,1.3) for _ in range(capacity+1)])
    data['model_variant']='coupled_extension'
    data['original_dimensions']=dict(ORIGINAL)
    data['shared_premium_reserve']={'maximum_blocks':capacity,'trips_per_block':6,'standard_wage_per_km':1.3,
        'initial_reserve_probability':(weights/weights.sum()).tolist(),
        'coupling':'Premium-pay driver trips in any of the three service areas debit the same daily reserve. The balance carries across the remaining clock hours. The opening balance is observed before the first pricing decision.'}
    return data

def generate(seed, scale="large"):
    r=random.Random(seed)
    d=market(dict(small=3,medium=5,large=9)[scale],r)
    if scale=='large':
        add_shared_reserve(d,r,348)
        d['shared_premium_reserve'].update(trips_per_block=1, accounting='individual-premium-trip-v2')
    return d,{}


PROBLEM = "P0115"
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
