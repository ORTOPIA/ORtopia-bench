"""Exact two-stage nonanticipative insertion solver. Distances and all weighted costs are integers."""
import csv
import json
from fractions import Fraction
from pathlib import Path

HERE=Path(__file__).resolve().parent
def read(name):
    with (HERE/name).open() as f:return [{k:int(v) for k,v in row.items()} for row in csv.DictReader(f)]
def positions(q):
    return [(a,b) for a in range(q+1) for b in range(a+1,q+2)]
def distance(p,q):return abs(p[0]-q[0])+abs(p[1]-q[1])
def price(state):
    p,load,route=state
    clock=cost=0
    for q,change in route:
        step=distance(p,q)
        cost+=load*step
        clock+=step
        if change==1:cost+=clock
        load+=change
        if not 0<=load<=2:return None
        p=q
    assert load==0
    return cost
def inject(state,request):
    p,load,old=state
    for a,b in positions(len(old)):
        route=list(old);route.insert(a,(request[0],1));route.insert(b,(request[1],-1))
        s=(p,load,tuple(route));cost=price(s)
        if cost is not None:yield (a+1,b+1),s,cost
def advance(state,budget):
    p,load,route=state
    for k,(q,change) in enumerate(route):
        length=distance(p,q)
        if length>budget:
            x,y=p;ex,ey=q
            dx=min(abs(ex-x),budget)
            x+=dx if ex>=x else -dx
            y+=(budget-dx) if ey>=y else -(budget-dx)
            return (x,y),load,route[k:]
        budget-=length;p=q;load+=change
    return p,load,()
def best_event(s,request):
    return min((cost-price0,a,b) for (a,b),_,cost in inject(s,request) for price0 in [price(s)])

def main():
    spec=json.loads((HERE/"instance.json").read_text());speed=spec["speed_ft_s"]
    xy={r["zone"]:(r["x_ft"],r["y_ft"]) for r in read("zones.csv")}
    fleet=[((r["x_ft"],r["y_ft"]),1,((xy[r["dest"]],-1),)) for r in read("fleet.csv")]
    first=[xy[x] for x in spec["root_od"]]
    baseline=sum(map(price,fleet))
    roots=[(j,a,b,s,cost-price(fleet[j])) for j,st in enumerate(fleet) for (a,b),s,cost in inject(st,first)]
    branch=read("branches.csv");M=sum(row["count"] for row in branch)
    totals=[0]*len(roots)
    def leaves(row):
        delay=row["elapsed_s"]*speed;request=[xy[row["origin"]],xy[row["dest"]]]
        original=[advance(s,delay) for s in fleet]
        base=[price(s) for s in original]
        allcost=sum(base)
        best=sorted((diff,j,a,b) for j,s in enumerate(original) for diff,a,b in [best_event(s,request)])
        for j,a,b,changed,_ in roots:
            updated=advance(changed,delay)
            delta,u,v=best_event(updated,request)
            own=(delta,j,u,v)
            other=best[0] if best[0][1]!=j else best[1]
            bestdelta,car,pa,pb=min(own,other)
            yield allcost-base[j]+price(updated)+bestdelta,(car,pa,pb)
    for row in branch:
        for z,(value,_) in enumerate(leaves(row)):totals[z]+=row["count"]*(value-baseline)
    k=min(range(len(roots)),key=lambda n:(totals[n],n))
    greedy=min(range(len(roots)),key=lambda n:(roots[n][4],n))
    num,den=totals[k],speed*M
    with (HERE/"root-values.csv").open("w",newline="") as out:
        writer=csv.writer(out,lineterminator="\n");writer.writerow(["vehicle0","pickup_rank1","delivery_rank1","weighted_increment_ft"])
        writer.writerows([*roots[i][:3],totals[i]] for i in range(len(roots)))
    with (HERE/"policy.csv").open("w",newline="") as out:
        writer=csv.writer(out,lineterminator="\n");writer.writerow(["elapsed_s","origin","dest","vehicle0","pickup_rank1","delivery_rank1","fleet_cost_ft"])
        for row in branch:
            from itertools import islice
            val,act=next(islice(leaves(row),k,None))
            writer.writerow([row["elapsed_s"],row["origin"],row["dest"],*act,val])
    sol=dict(proven_optimal=True,root_action=roots[k][:3],initial_fleet_cost_ft=baseline,weighted_increment_ft=num,
        divisor_to_passenger_seconds=den,optimal_expected_increment_seconds=str(Fraction(num,den)),
        expected_last_issue_cost_seconds=str(Fraction(num,den)+Fraction(baseline,speed)),optimal_root_count=totals.count(num),
        myopic_root_action=roots[greedy][:3],myopic_root_with_optimal_recourse_increment_seconds=str(Fraction(totals[greedy],den)),
        scope="Full finite two-issue input; all vehicle and precedence/capacity-feasible rank choices and all observed next-request branches.")
    (HERE/"solution.json").write_text(json.dumps(sol,indent=2)+"\n");print(sol)
if __name__=="__main__":main()
