import random, math


def generate(seed, scale="large"):
    r = random.Random(int(seed))
    n={"small":5,"medium":12,"large":150}[scale]
    O=2*n+1
    coords=[(0,0)]+[(r.randint(1,8),r.randint(1,8)) for _ in range(n)]+[(r.randint(13,22),r.randint(13,22)) for _ in range(n)]+[(10,10)]
    coords=[(x+.002*i,y) if 1<=i<=2*n else (x,y) for i,(x,y) in enumerate(coords)]
    L=list(range(1,n+1));D=list(range(n+1,2*n+1));K=max(2,(n+3)//4)
    t=[[round(math.dist(a,b),3) for b in coords] for a in coords]
    node_list=[dict(id=i,coordinates=c,type="depot" if i==0 else "interchange" if i==O else "pickup" if i<=n else "delivery") for i,c in enumerate(coords)]
    A=[(a,b) for a in [0,*L] for b in [*L,O] if a!=b and (a,b)!=(0,O)]
    A += [(a,b) for a in [O+1,*D] for b in [*D,O+2] if a!=b and (a,b)!=(O+1,O+2)]
    def phys(k):return 0 if k==O+2 else O if k==O+1 else k
    costs={}
    for k in range(K):
        costs[str(k)]={}
        for a,b in A:costs[str(k)].setdefault(str(a),{})[str(b)]=round((1+.04*k)*t[phys(a)][phys(b)],3)
    horizon=90+12*n
    passengers=[dict(id=i,pickup_coordinates=coords[i],delivery_coordinates=coords[i+n],q_i=r.randint(1,3),
                     e_i_pickup=0,l_i_pickup=horizon,e_i_delivery=0,l_i_delivery=horizon) for i in L]
    if len(set(x["q_i"] for x in passengers))==1:
        passengers[-1]["q_i"] = 1 + passengers[-1]["q_i"] % 3
    loads = [x["q_i"] for x in passengers]
    # Even assigning one customer to every other vehicle must not
    # make the hard capacity redundant on either leg.
    Q = min(max(sum(loads[i::K]) for i in range(K)) + r.randint(0,1), sum(sorted(loads)[K-1:])-1)
    pars=dict(passenger_requests=passengers,n=n,K=K,Q_k=Q,T_k=horizon,L=2*horizon,beta=1,alpha=5,gamma=1,
              rho_crowding_factor=1,rho=.6,M=40*horizon,t_ij=t,A=A,c_ijk=costs,node_list=node_list,
              virtual_node_time_windows={str(k):[0,horizon] for k in [0,O,O+1,O+2]})
    return {"instances":[{"name":"Synthetic two-trip dial-a-ride","parameters":pars}]}, {}


PROBLEM = "P0047"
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
