from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'field_case_20261207'
ANSWER=PROJECT/'solutions'/'real'/'field_case_20261207'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'optimal_solution.json'
PID='P0469'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)
def implied(v,p):
    a,b,o=v
    assert len(v)==3 and o>0 and min(v)>=0 and max(a,b)<=o
    return [F(n*price,(n+o)*max(p))for n,price in zip([a,b],p)]

def train(v,p):
    q=implied(v,p)
    return int(q[1]>q[0])


if __name__=='__main__':
 x=rd(INPUT)
 chosen=train(x['training_counts']+[x['training_outside']],x['prices_cents'])
 plan={'fixed_offer':x['brands'][chosen]}
 print(json.dumps(dict(problem_id=PID,instance_id=ANSWER.name,instance_sha256=sha(INPUT),decisions=plan)))
