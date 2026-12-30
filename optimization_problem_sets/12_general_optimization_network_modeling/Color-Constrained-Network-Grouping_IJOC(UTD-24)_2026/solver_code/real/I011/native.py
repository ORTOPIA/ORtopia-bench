from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'I011'
ANSWER=PROJECT/'solutions'/'real'/'I011'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'optimal_solution.json'
PID='P0435'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import lzma,shutil
ROOT=HERE
BASE=DATA
read=rd
def save(p,x):p.write_text(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n')
def unpack(p,dst):
    if p.is_file():return p
    if not dst.is_file():
        with lzma.open(str(p)+'.xz','rb')as r,dst.open('wb')as w:shutil.copyfileobj(r,w)
    return dst
