from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'empirical_01'
ANSWER=PROJECT/'solutions'/'real'/'empirical_01'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0486'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import subprocess
if __name__=='__main__':
    x=rd(INPUT)
    assert x['capacity']==33 and x['days']==7 and sha(INPUT)=='64b80672a1d886a8b5a05b166e8856893323486f3c151b111a49a23001e9e70e'
    subprocess.run(['g++','-std=c++17','-O3',str(HERE/'curves.cpp'),'-o','curves'],check=True)
    subprocess.run(['./curves',*map(str,[372, 21, 33, 7, 1, 66011, 1000000, 'policy'])],check=True)
    assert sha('policy.bin')=='9934f6ca2b445af013534e22951d95669409a9bd714d70739c4d4532351ec49f'
    print('Verified integer policy table')
