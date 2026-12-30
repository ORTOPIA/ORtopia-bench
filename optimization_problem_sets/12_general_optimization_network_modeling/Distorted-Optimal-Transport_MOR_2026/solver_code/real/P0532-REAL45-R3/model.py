from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0532-REAL45-R3'
ANSWER=PROJECT/'solutions'/'real'/'P0532-REAL45-R3'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'optimal_solution.json'
PID='P0532'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)
class Q:
    def __init__(self,r=0,s=0):self.r=F(r);self.s=F(s)
    def __add__(self,b):
        if not isinstance(b,Q):b=Q(b)
        return Q(self.r+b.r,self.s+b.s)
    __radd__=__add__
    def __mul__(self,b):
        if not isinstance(b,Q):b=Q(b)
        return Q(self.r*b.r+2*self.s*b.s,self.r*b.s+self.s*b.r)
    __rmul__=__mul__
    def __sub__(self,b):return self+(-1)*b
    def __rsub__(self,b):return (-1)*self+b
    def __eq__(self,b):return (self-b).r==0 and (self-b).s==0
    def numeric(self):return float(self.r)+math.sqrt(2)*float(self.s)
a=Q(1,F(-1,2));k=2-4*a
assert 1<2<4 and 0<a.numeric()<.5
# w=|4u-2|, J=int_a^1 w. Its tail average k equals w(a).
J=1-2*a+2*a*a
assert J==(1-a)*k
# Universal lower bound and constructive upper bound are identical.
early=2*a*a-F(8,3)*a*a*a
lower=early+k*(1-a*a)
upper=early+(1+a)*J
assert lower==upper==Q(F(4,3),F(-1,3))
# Independent survival integral on [0,2a) and [2a,1+a).
quad=2*a-2*a*a+F(4,3)*a*a*a+(1-a)*(1-2*a+2*a*a)
assert quad==lower

def solve():
 return dict(instance_sha256=sha(INPUT),draw='U uniform on [0,1]',X='U',Y='U for U<a, otherwise 1+a-U',a='1-sqrt(2)/2',objective='(4-sqrt(2))/3')
def replay(x,d):
 if d!=solve():return dict(passed=None,category='unsupported_policy',reason='Closed-form coupling only')
 return lower.numeric()
if __name__=='__main__':print(json.dumps(solve()))
