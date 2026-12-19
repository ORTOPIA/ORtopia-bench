import random


def generate(seed,scale="large"):
    r=random.Random(seed)
    n={'small':6,'medium':32,'large':500001}[scale]
    # Coupled quantiles give FOSD with genuinely overlapping support.
    x=[r.randint(1,5)]
    for _ in range(n-1):
        x.append(x[-1]+r.randint(1,4))
    gap=r.randint(1,max(1,n//3))
    y=x[gap:]+[x[-1]+3*(i+1) for i in range(gap)]
    units=[r.randint(1,7) for _ in x]
    total=1<<(sum(units)-1).bit_length()
    t,e=divmod(total-sum(units),n)
    p=[(v+t+int(j<e))/total for j,v in enumerate(units)]
    def graph_for(z):
        mass,b=1,0
        values=[0]
        for v,w in zip(z,p):
            values.append(b+mass*v)
            mass-=w
            b+=v*w
        return dict(kind="pwl",x=[0]+z+[z[-1]+1],y=values+[b])
    prior=r.choice([.25,.5,.75])
    demand={key:dict(kind='finite_discrete',support=z,probabilities=p) for key,z in zip(('L','H'),(x,y))}
    return dict(instance_id=scale+"_"+str(seed),p=20,c=r.randint(1,4),k=r.uniform(.4,10)*gap,
                reservation_profit=0,demand=demand,**{'lambda':prior},
                derived=dict(F_N=dict(kind='mixture',components=['H','L'],weights=[prior,1-prior]),
                             expected_sales={key:graph_for(d['support']) for key,d in demand.items()})),{}


PROBLEM = "P0471"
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
