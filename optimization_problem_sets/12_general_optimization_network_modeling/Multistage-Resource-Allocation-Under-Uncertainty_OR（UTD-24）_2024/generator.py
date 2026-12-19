import random


def generate(seed, scale="large"):
    r = random.Random(int(seed))
    size = {"small":3,"medium":5,"large":10}[scale]
    rng = r
    stages=[];nodes=[];policy={}
    for t in range(size):
        stage=f"T{t}";dim=t+5
        var=[dict(name=f"x{j}",lb=0,ub=7,vtype="INTEGER") for j in range(dim)]
        stages.append(dict(id=stage,variables=var))
        for j in range(2**t):
            key=f"N{t}_{j}"; parent=f"N{t-1}_{j//2}" if t else None
            x=[rng.randint(1,5) for i in var];policy[key]=x

            def block(n,sign):
                return [[sign*(int(i==j) if j<2 else r.randint(1,3)) for j in range(n)] for i in range(2)]
            A=block(dim,1)
            prev=policy[parent] if parent else []
            B=block(len(prev),-1)
            def dot(a,b):
                return sum(s*t for s,t in zip(a,b))
            rhs=[dot(u,x)+dot(w,prev) for u,w in zip(A,B)]
            limits=[]
            for _ in range(2):
                coeff=[r.randint(1,3) for _ in x]
                limits.append(dict(coefficients=coeff,sense="<=",rhs=dot(coeff,x)+r.randint(0,3)))
            nodes.append(dict(id=key,parent=parent,stage=stage,probability=1/(2**t),A=A,B=B,b=rhs,
                              objective=[r.randint(1,9) for _ in x],local_constraints=limits))
    return dict(model_variant="baseline",stages=stages,scenario_tree={"nodes":nodes}), {}


PROBLEM = "P0082"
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
