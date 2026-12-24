"""Exact stationary weights with a certified geometric remainder on each side."""
from fractions import Fraction as F
import json
from pathlib import Path
data=json.loads(Path("instance.json").read_text())
taxi,party=map(F,data["arrival_rates"])
cab_hazard,party_hazard=map(F,data["patience_hazards"])
cut=128
def weights(up,opposite,hazard):
    w=F(1)
    mass=F(0)
    for n in range(1,cut+1):
        w *= up/(opposite+n*hazard)
        mass += w
    q=up/(opposite+(cut+1)*hazard)
    assert q<1
    return mass,w*q/(1-q)
pos,tp=weights(taxi,party,cab_hazard)
neg,tn=weights(party,taxi,party_hazard)
z=1+pos+neg
g=party*pos+taxi*neg
scale=10**12
lower=(g/(z+tp+tn)*scale).__floor__()
upper=((g+party*tp+taxi*tn)/z*scale).__ceil__()
assert upper-lower<=2
result=dict(policy="At every event match min(taxis,parties) cross-type pairs, no same-type pairs.",
            status="globally_optimal_for_calibrated_DSM-R",signed_state="taxis minus parties",
            cutoff_per_side=cut,certified_rate_per_hour=[str(F(lower,scale)),str(F(upper,scale))],
            decimal_bracket=[lower/scale,upper/scale],expression="(lambda_party*sum(w_pos)+lambda_taxi*sum(w_neg))/(1+sum(w_pos)+sum(w_neg))")
Path("solution.json").write_text(json.dumps(result,indent=2)+"\n")
print(result["decimal_bracket"])
