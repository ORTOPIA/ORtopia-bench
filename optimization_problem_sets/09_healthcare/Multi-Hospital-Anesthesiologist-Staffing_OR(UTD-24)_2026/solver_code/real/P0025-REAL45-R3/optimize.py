from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0025-REAL45-R3'
ANSWER=PROJECT/'solutions'/'real'/'P0025-REAL45-R3'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'optimal_solution.json'
PID='P0025'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

from roster25 import solve_roster,proof_lb,gzip,np
x=rd(INPUT)
D=np.frombuffer(gzip.decompress((DATA/'demand-vectors.u8.gz').read_bytes()),np.uint8).reshape(-1,11).astype(np.int64)
proof=proof_lb(x,2228500)
plan=solve_roster(x,D,[6,1,1,3,4,7,8,8,21,11,5],11)
print(json.dumps(plan,default=int))
