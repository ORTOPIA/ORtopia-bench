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
RESULT=ANSWER/'optimal_solution.json'
PID='P0508'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

x=rd(INPUT);dec=rd(RESULT)['decisions']
rp=F(x['R_principal']);ra=F(x['R_agent']);rho=F(x['rho'])
la=F(x['lambda_effort']);ls=F(x['lambda_shirk']);b=F(x['b'])
w=[[(ra*F(v)+la*ra/rho)/(rho+x['n']*la)for v in row]for row in dec['allocations']]
assert max(map(max,w))<=F(x['W_max'])
assert all((ls-la)*(w[r][i]-w[i+1][i])>=b*F(v)for r,row in enumerate(dec['allocations'])for i,v in enumerate(row)if F(v)>0)
dec['promises']=[[str(v)for v in row]for row in w]
print(json.dumps(dict(decisions=dec,objective=str((rp-la*F(x['C']))/rho))))
