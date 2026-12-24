"""Build exact integer conditional route costs and solve the full two-step problem."""
import csv
import hashlib
import json
import subprocess
from pathlib import Path
import numpy as np
from network import Network

here=Path(__file__).resolve().parent
def rows(n):
    with (here/n).open() as f:return list(csv.DictReader(f))
def write_csv(n,head,data):
    with (here/n).open("w",newline="") as f:
        w=csv.writer(f,lineterminator="\n");w.writerow(head);w.writerows(data)
def variants(sequence,pick,drop):
    for a in range(len(sequence)+1):
        u=list(sequence);u.insert(a,(pick,1))
        for b in range(a+1,len(u)+1):
            v=list(u);v.insert(b,(drop,-1));yield a+1,b+1,v
def advance(net,state,dt):
    pos,load,stops=state
    for k,(d,sign) in enumerate(stops):
        dist=net.endpoint(pos,d)[0]
        if dist>dt:return net.progress(pos,d,dt),load,stops[k:]
        dt-=dist;load+=sign;pos=(d,d,0)
    return pos,load,[]
def scalar(net,state,alpha):
    pos,load,stops=state
    clock=cost=0
    for d,sgn in stops:
        dt=net.endpoint(pos,d)[0];clock+=dt;cost+=(load+1)*dt+(alpha*clock if sgn>0 else 0)
        load+=sgn;assert 0<=load<=3;pos=(d,d,0)
    assert load==0
    return cost
def main():
    spec=json.loads((here/"instance.json").read_bytes());alpha=spec["waiting_weight"];tau=spec["tau_s"]
    net=Network([tuple(map(int,r.values())) for r in rows("links.csv")])
    n=max(net.graph)+1;matrix=np.zeros((n,n),dtype=np.int64)
    for (a,b),dist in net.dist.items():matrix[a,b]=dist
    fdata=rows("forecast.csv");pu,de,prob=np.array([tuple(map(int,r.values())) for r in fdata]).T
    H=len(pu);M=int(sum(prob))
    vehicles=[((int(r["edge_u"]),int(r["edge_v"]),int(r["seconds_from_u"])),1,[(int(r["dropoff"]),-1)]) for r in rows("fleet.csv")]
    base=sum(scalar(net,s,alpha) for s in vehicles)
    ordinary=[advance(net,s,tau) for s in vehicles]
    c0=[scalar(net,s,alpha) for s in ordinary];total0=sum(c0)
    roots=[];changed=[];shift=[]
    for j,(pos,load,old) in enumerate(vehicles):
        for a,b,route in variants(old,*spec["root_od"]):
            state=advance(net,(pos,load,route),tau)
            roots.append((j,a,b));changed.append(state);shift.append(scalar(net,state,alpha)-c0[j])
    def coeffs(s):
        (a,b,x),load,seq=s
        first=matrix[a] if a==b else np.minimum(x+matrix[a],net.graph[a][b]-x+matrix[b])
        basecost=scalar(net,s,alpha);arr=[];labels=[]
        for pa,pb,route in variants(seq,pu,de):
            dlast=None;l=load;time=0;v=0
            for dest,sign in route:
                dt=first[dest] if dlast is None else matrix[dlast,dest]
                time=time+dt;v=v+(1+l)*dt+(alpha*time if sign==1 else 0)
                l+=sign;assert 0<=l<=3;dlast=dest
            assert l==0
            col=v-basecost
            assert col.min()>=0 and col.max()<2**31
            arr.append(col.astype("<i4"));labels.append((pa,pb))
        return labels,np.stack(arr)
    records=[];blocks=[];best=[];local=[];chunk=[];idx=0;start=0
    states=ordinary+changed
    for g,state in enumerate(states):
        labs,arr=coeffs(state);b=arr.argmin(axis=0)
        best.append(arr[b,np.arange(H)].astype(np.int64));local.append(b);chunk.append(arr.tobytes())
        records.extend((g,a,k) for a,k in labs)
        if (g+1)%16==0 or g+1==len(states):
            data=b"".join(chunk);chunk=[]
            packed=subprocess.check_output(["zstd","-q","-9","-c"],input=data)
            name=f"coefficients-{start:04d}.zst";(here/name).write_bytes(packed)
            blocks.append(dict(file=name,first_group0=start,groups=g+1-start,first_option0=idx,
                options=len(data)//(4*H),raw_bytes=len(data),raw_sha256=hashlib.sha256(data).hexdigest(),sha256=hashlib.sha256(packed).hexdigest()))
            start=g+1;idx=len(records)
    F=len(vehicles);R=len(roots)
    orig=np.stack(best[:F])
    ordering=np.argsort(orig,axis=0,kind="stable");hidx=np.arange(H)
    first,second=ordering[:2]
    values=[];argbest=None;tree=None;bestscore=None
    for r,(j,a,b) in enumerate(roots):
        outside=np.where(first!=j,first,second)
        ordinary_cost=orig[outside,hidx];changed_cost=best[F+r]
        use=(changed_cost<ordinary_cost)|((changed_cost==ordinary_cost)&(j<outside))
        incremental=total0+shift[r]-base+np.minimum(ordinary_cost,changed_cost)
        score=int(incremental@prob);values.append(score)
        if bestscore is None or score<bestscore:
            bestscore=score;argbest=r;group=np.where(use,F+r,outside)
            tree=[(int(k),int(local[k][h]),int(incremental[h])) for h,k in enumerate(group)]
    lookup={}
    for g,a,b in records:lookup.setdefault(g,[]).append((a,b))
    arows=[]
    for h,(g,opt,cost) in enumerate(tree):
        j=g if g<F else roots[g-F][0]
        arows.append((int(pu[h]),int(de[h]),j,*lookup[g][opt],cost))
    write_csv("policy.csv",["pickup","dropoff","vehicle0","pickup_rank1","delivery_rank1","increment_s"],arows)
    write_csv("roots.csv",["vehicle0","pickup_rank1","delivery_rank1","changed_vehicle_cost_delta_s","optimal_weighted_increment_s"],[(*a,sh,v) for a,sh,v in zip(roots,shift,values)])
    write_csv("options.csv",["group0","pickup_rank1","delivery_rank1"],records)
    n_ordinary=sum(g<F for g,_,_ in records);n_changed=len(records)-n_ordinary
    per_car=[len(lookup[j]) for j in range(F)]
    joint=H*sum(n_ordinary-per_car[j]+len(lookup[F+i]) for i,(j,_,_) in enumerate(roots))
    info=dict(axes="row-major signed little-endian int32; rows follow options.csv, columns follow forecast.csv",
        blocks=blocks,ordinary_options=n_ordinary,conditional_options=n_changed,original_fleet_cost_s=base,unmodified_fleet_at_prediction_s=total0,
        binary_variables=R+H*len(records),structural_linear_rows=1+H*(1+F+R),explicit_feasible_joint_leaf_actions=joint)
    (here/"matrix.json").write_text(json.dumps(info,indent=2)+"\n")
    from fractions import Fraction
    sol=dict(proven_optimal=True,root_action=roots[argbest],root_ordinal0=argbest,optimal_root_ties=values.count(bestscore),
        weighted_numerator_s=bestscore,denominator=M,expected_cost_increment_s=str(Fraction(bestscore,M)),expected_terminal_fleet_cost_s=str(Fraction(bestscore,M)+base),
        expected_cost_scope="Driver and passenger travel time plus twice passenger waiting time, as forecast at the second issue, less the pre-insertion fleet baseline.")
    (here/"solution.json").write_text(json.dumps(sol,indent=2)+"\n");print(sol,info["binary_variables"],info["structural_linear_rows"],joint)
if __name__=="__main__":main()
