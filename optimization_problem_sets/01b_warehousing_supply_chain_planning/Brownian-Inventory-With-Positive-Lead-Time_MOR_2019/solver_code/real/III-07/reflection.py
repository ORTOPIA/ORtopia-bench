import argparse
import fcntl
from fractions import Fraction
from hashlib import sha256
import json
import math
from pathlib import Path
from statistics import NormalDist
import time

HERE=Path(__file__).resolve().parent
ARCH=HERE if (HERE/'case.json').exists() else HERE.parent
def load(p):return json.loads(p.read_bytes())
def save(name,data):
    out=HERE/name
    tmp=out.with_suffix('.tmp')
    tmp.write_text(json.dumps(data,indent=2)+'\n');tmp.replace(out)
def digest(p):return sha256(p.read_bytes()).hexdigest()
def choose(c):
    values=[Fraction(x) for _,x in c['selected_days']]
    a=sum(values)/len(values);v=sum((x-a)**2 for x in values)/len(values)
    g=float(Fraction(c['discount_per_day']));sd=math.sqrt(v);root=math.sqrt(float(a*a)+2*g*float(v))
    r=float(v)/(float(a)+root);mu=float(a)
    Phi=lambda x:math.erfc(-x/math.sqrt(2))/2
    phi=lambda x:math.exp(-x*x/2)/math.sqrt(2*math.pi)
    # P(c+R+sigma*Z < 0), R exponential with mean r and independent of Z.
    def shortage_prob(offset):
        return Phi(-offset/sd)-math.exp(offset/r+sd**2/(2*r*r))*Phi(-offset/sd-sd/r)
    target=(1+g*math.exp(g))/4
    lo,hi=0.,sd*2
    assert shortage_prob(lo)>target>shortage_prob(hi)
    for _ in range(60):
        mid=(lo+hi)/2
        if shortage_prob(mid)>target:lo=mid
        else:hi=mid
    floor=Fraction(round((mu+(lo+hi)/2)*1000000),1000000)
    offset=float(floor-a)
    discount=math.exp(-g)
    transient=4*sd*phi(0)*sum((-g)**k/(math.factorial(k)*(k+1.5)) for k in range(6))
    loss=sd*phi(offset/sd)-(offset+r)*Phi(-offset/sd)+r*math.exp(offset/r+sd**2/(2*r*r))*Phi(-offset/sd-sd/r)
    policy_cost=offset+(mu+root)/(2*g)+transient+discount/g*(offset+r+4*loss)
    z=NormalDist().inv_cdf((3-g*math.exp(g))/4)
    lower=mu/g+transient+discount/g*4*sd*phi(z)
    return dict(problem='III-07',floor=str(floor),drift=str(-a),variance=str(v),target_probability=target,
                policy='Ydown(t)=0, Yup(t)=floor-a-min(W(s): 0<=s<=t), including the initial atom.',
                diagnostic_cost=policy_cost,diagnostic_global_lower=lower,global_optimality=False,
                previous_case_sha256=digest(ARCH/'case.json'),previous_solution_sha256=digest(ARCH/'solution.json'))
