"""Exact search of the feasible assignments and orders, retaining the witness in native variables."""
import itertools,json
from fractions import Fraction
from pathlib import Path

root=Path(__file__).resolve().parent
d=json.loads((root/"instance.json").read_bytes())
sc=d["scenarios_seconds"];n=len(sc);end=d["room_regular_end_seconds"]
# Objective unit is 1/(24*N) USD; the source prices are 150/3600=1/24
# and 450/3600=3/24 USD per second. Activation and opening are positive.
def clocks(order,room,staff,sample):
    starts=[0]*5;ar=[0]*3;rr=[0]*4
    for i in order:
        a=staff[i];r=room[i];starts[i]=max(rr[r],ar[a])
        rr[r]=ar[a]=starts[i]+sample[i]
    return starts,[max(0,x-end) for x in ar[:2]]+[0],[max(0,x-end) for x in rr]
def score(order,room,staff,fixed):
    result=fixed
    for sample in sc:
        _,a,r=clocks(order,room,staff,sample)
        result+=sum(a)+3*sum(r)
    return result
def load_bound(room,staff,fixed):
    v=fixed
    for ds in sc:
        a=[0]*3;r=[0]*4
        for i,q in enumerate(ds):
            a[staff[i]]+=q;r[room[i]]+=q
        v+=sum(max(0,t-end) for t in a[:2])+3*sum(max(0,t-end) for t in r)
    return v

# Every feasible global precedence relation extends to a total order. Permuting
# the four Gastro labels throughout the finite sample preserves its probability
# measure, so their relative order can be fixed while all five Med insertions
# are considered. The two regular providers and rooms of each same type can
# likewise be canonically labeled by first use.
orders=[tuple([*range(1,k+1),0,*range(k+1,5)]) for k in range(5)]
by_policy={}
count=0
for gastro in itertools.product(range(2,4),repeat=3):
    room=(0,2,*gastro)
    for staff in itertools.product(range(3),repeat=5):
        regular=[a for a in staff if a!=2]
        if regular and regular[0]!=0:continue
        fixed=(900*len(set(room))+1000*(2 in staff))*24*n
        key=(len(set(room)),2 in staff)
        lb=load_bound(room,staff,fixed)
        if key in by_policy and lb>=by_policy[key][0]:continue
        for order in orders:
            count+=1
            cost=score(order,room,staff,fixed)
            if key not in by_policy or cost<by_policy[key][0]:
                by_policy[key]=(cost,room,staff,order)
best,room,staff,order=min(by_policy.values())
# Retain only precedence implied by actual resource sharing and its closure;
# do not unnecessarily serialize independent resources.
u=[[0]*5 for _ in range(5)]
for k,i in enumerate(order):
    for j in order[k+1:]:
        if room[i]==room[j] or staff[i]==staff[j]:u[i][j]=1
for k in range(5):
    for i in range(5):
        for j in range(5):u[i][j]|=u[i][k]&u[k][j]
z=[[int(r==r0) for r in range(4)] for r0 in room]
x=[[int(a==a0) for a in range(3)] for a0 in staff]
beta=[[[int(u[i][j] and room[i]==room[j]==r) for j in range(5)] for i in range(5)] for r in range(4)]
alpha=[[[int(u[i][j] and staff[i]==staff[j]==a) for j in range(5)] for i in range(5)] for a in range(3)]
samples=[]
for s in sc:
    times,ao,ro=clocks(order,room,staff,s)
    samples.append(dict(actual_start=times,anes_overtime=ao,room_overtime=ro))
out=dict(problem_id="P0181",instance_id="I011",objective=str(Fraction(best,24*n)),bound=str(Fraction(best,24*n)),
         dollar_integer_numerator=best,dollar_common_denominator=24*n,orders_scored_after_screen=count,
         resource_policy_minima=[dict(room_count=k[0],call_in=k[1],dollars=str(Fraction(v[0],24*n))) for k,v in sorted(by_policy.items())],
         room=room,anes=staff,topological_order=order,x=x,z=z,y=[0,0,int(2 in staff)],v=[int(r in room) for r in range(4)],
         planned_start=[0]*5,u=u,alpha=alpha,beta=beta,recourse=samples)
(root/"result.json").write_text(json.dumps(out,indent=2)+"\n")
print(out["objective"],out["resource_policy_minima"],room,staff,order)
