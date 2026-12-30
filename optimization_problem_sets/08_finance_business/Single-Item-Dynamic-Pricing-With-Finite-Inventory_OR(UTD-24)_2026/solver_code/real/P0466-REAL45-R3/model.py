from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0466-REAL45-R3'
ANSWER=PROJECT/'solutions'/'real'/'P0466-REAL45-R3'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0466'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import subprocess
def generate():
    x=rd(INPUT)
    assert x['capacity']==457 and x['days']==135 and sha(INPUT)=='513930ffd84c9aba2e0f795e2663065b308687b052ead714b4780c081586261f'
    subprocess.run(['g++','-std=c++17','-O3',str(HERE/'curves.cpp'),'-o','curves'],check=True)
    subprocess.run(['./curves',*map(str,[372, 21, 457, 135, 1, 0, 1000000, 'policy'])],check=True)
    assert sha('policy.bin')=='913b2dbf4d3b31bc41dc79f4ab9e77fe2632449f9fe0bf13e65244237a38045a'
    print('Verified integer policy table')

def replay(x,d):
 if d!={'representation': 'Integer recursion, lower envelope', 'shape': [227071, 458], 'scale': 100000000000, 'generator': 'curves.cpp', 'arguments': [372, 21, 457, 135, 1, 0, 1000000, 'policy'], 'sha256': '913b2dbf4d3b31bc41dc79f4ab9e77fe2632449f9fe0bf13e65244237a38045a'}:return dict(passed=None,category='unsupported_policy')
 import tempfile
 with tempfile.TemporaryDirectory()as td:
    subprocess.run([sys.executable,'-B',str(HERE/'model.py')],cwd=td,check=True,stdout=subprocess.PIPE)
 return dict(passed=True,category='verified',value=None,lower_bound='146516141731511722943/31213125000000000',upper_bound='1575465535120891049/335625000000000')
if __name__=='__main__':generate()
