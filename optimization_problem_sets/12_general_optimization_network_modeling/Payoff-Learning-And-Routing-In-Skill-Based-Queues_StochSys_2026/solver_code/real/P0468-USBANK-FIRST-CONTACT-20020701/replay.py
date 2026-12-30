from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0468-USBANK-FIRST-CONTACT-20020701'
ANSWER=PROJECT/'solutions'/'real'/'P0468-USBANK-FIRST-CONTACT-20020701'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'optimal_solution.json'
PID='P0468'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import tempfile
sys.path.insert(0,str(PROJECT/'feasibility_checker'))
import empirical
with tempfile.TemporaryDirectory()as wd:
 result=empirical.check(PID,INPUT,RESULT,P(wd))
 print(json.dumps(result,default=str))
