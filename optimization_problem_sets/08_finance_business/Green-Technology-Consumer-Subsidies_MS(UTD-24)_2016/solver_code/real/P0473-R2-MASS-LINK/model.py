from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0473-R2-MASS-LINK'
ANSWER=PROJECT/'solutions'/'real'/'P0473-R2-MASS-LINK'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'optimal_solution.json'
PID='P0473'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)
from checker import *

def solve(x):
 b,d,h,c,s,G=validate(x)
 price=c+G/b
 target_mean=G+s*(c/price)**2
 subsidy=price-(d-target_mean)/b
 quantity=target_mean+s-2*s*c/price
 obj=str(G*subsidy)
 return dict(pid='P0473',instance_sha256=sha(INPUT),model_sha256=x['model_sha256'],decisions=dict(p=str(price),q=str(quantity),r=str(subsidy)),objective=obj,lower=obj,upper=obj)


def replay(x,d):
    packet=solve(x)
    packet['decisions']=d
    return check(x,packet)
if __name__=='__main__':print(json.dumps(solve(rd(INPUT)),indent=2))
