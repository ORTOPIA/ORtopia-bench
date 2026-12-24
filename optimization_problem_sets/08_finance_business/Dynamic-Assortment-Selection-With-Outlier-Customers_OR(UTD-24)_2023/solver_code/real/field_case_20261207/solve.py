"""Compute case-specific policies, objectives, and bounds using only the frozen input."""
import json
import math
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

def run(pid,c):
    if pid=='P0469':
        def scores(ns):
            return [F(p,max(c['prices_cents']))*F(n,max(ns)+n) for p,n in zip(c['prices_cents'],ns)]
        training=scores(c['training_counts']);i=training.index(max(training))
        evaluation=scores(c['evaluation_counts']);regret=c['periods']*(max(evaluation)-evaluation[i])
        return dict(optimal=regret==0,value=str(regret),fixed_offer=c['brands'][i],regret_unit='normalized revenue over horizon')

    raise ValueError(pid)

if __name__=='__main__':
    pid=json.loads(Path('source.json').read_text())['problem_id']
    print(json.dumps(run(pid,json.loads(Path('instance.json').read_text())),indent=2))
