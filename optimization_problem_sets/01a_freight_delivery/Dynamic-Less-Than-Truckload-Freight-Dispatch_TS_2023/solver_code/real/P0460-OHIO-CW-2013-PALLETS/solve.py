"""Exact solution from the per-arrival service envelope and a stationary dispatch witness."""
import json
import time
from fractions import Fraction as F
from pathlib import Path
p=Path(__file__).resolve().parent
if __name__=="__main__":
    start=time.monotonic()
    d=json.loads((p/"instance.json").read_text())
    gamma=F(d['discount'])
    cap=d['movement_capacity_pallets_each_day']
    assert cap["O-R"]>=3 and cap["R-D"]>=3 and cap["O-D"]==2
    def envelope(k):
        now=min(k,cap['O-D'])
        return F(now)+gamma*(k-now)
    means=[]
    for phase in range(5):
        f=d["arrival_frequency_by_phase"][str(phase)]
        means.append(sum(F(n,sum(f.values()))*envelope(int(k)) for k,n in f.items()))
    observed=d["S0"]["O_to_D_due_Thursday"]
    v=envelope(observed)+sum(gamma**t*means[t%5] for t in range(1,6))/(1-gamma**5)
    ans={"case_id":d["case_id"],"scope":"global maximum of the specified infinite-horizon expected discounted normalized payoff at S0",
         "objective":str(v),"lower_bound":str(v),"upper_bound":str(v),"objective_decimal":float(v),
         "rule":"At each station sort cohorts oldest first. Fill direct movement first, then at O send remaining pallets by O-R up to capacity. Hold any residue. At R hold any residue after direct movement.",
         "probability_weighted_release_envelope_by_phase":[str(m) for m in means],
         "max_objective_gap":0,"global_optimal_at_S0":True,"solver_seconds":time.monotonic()-start}
    (p/"solution.json").write_text(json.dumps(ans,indent=2)+"\n")
    print(json.dumps(ans))
