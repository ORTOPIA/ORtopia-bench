"""Compute case-specific policies, objectives, and bounds using only the frozen input."""
import json
import math
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

def run(pid,c):
    if pid=='P0445':
        p=c['reference_price_cents']/100; rate=c['reference_units']/c['reference_weeks']; n=c['inventory']; t=c['horizon_weeks']
        z=sum((rate*t)**j/math.factorial(j) for j in range(n+1))
        return dict(optimal=True,value=p*math.log(z),initial_price=p*(1+math.log(z/(z-(rate*t)**n/math.factorial(n)))))

    raise ValueError(pid)

if __name__=='__main__':
    pid=json.loads(Path('source.json').read_text())['problem_id']
    print(json.dumps(run(pid,json.loads(Path('instance.json').read_text())),indent=2))
