"""Original-domain verifier. This file is self-contained for the registered instance."""
from pathlib import Path
import json,math,hashlib
from decimal import Decimal
from fractions import Fraction as F
def require(c, reason):
    if not c:raise ValueError(reason)
def real(v):
    require(type(v) in (int,float,Decimal,str,F),'expected a finite decimal or rational')
    return F(str(v))
def binary(v):
    require(type(v) is int and v in (0,1),'binary domain')
    return v
def check(pid,instance,solution,scratch):
    if not __debug__:return {'passed':None,'category':'check_error','reason':'Python assertions disabled'}
    try:
        instance=Path(instance);solution=Path(solution)
        require(pid=='P0036','wrong model')
        data=instance.read_bytes()
        require(hashlib.sha256(data).hexdigest()=='df08125c9a4a6dfbf65382c5af94829fcffc55aa3acc0fa4f48118823231f93a','registered instance digest')
        obj=json.loads(data,parse_float=Decimal)
        pkt=json.loads(solution.read_bytes(),parse_float=Decimal)
        require(pkt.get('problem_id',pid)==pid and pkt.get('instance_id','I013')=='I013','instance binding')
        if 'instance_sha256' in pkt:require(pkt['instance_sha256']=='df08125c9a4a6dfbf65382c5af94829fcffc55aa3acc0fa4f48118823231f93a','wrong candidate input')
        value,detail=evaluate(obj,pkt['decisions'],instance.parent,solution.parent)
        cost=float(value)
        require(math.isfinite(cost),'objective not finite')
        return dict(passed=True,category='verified',value=cost,score_text=str(value),details=detail,optimality_checked=False)
    except FileNotFoundError as e:return dict(passed=None,category='missing_artifact',reason=str(e)[:240])
    except (AssertionError,ValueError,TypeError,KeyError,IndexError,ArithmeticError,AttributeError,OverflowError,StopIteration) as e:
        return dict(passed=False,category='invalid_candidate',reason=str(e)[:300] or 'constraint violation')

def evaluate(d,sol,images,folder):
    import gzip,io
    import numpy as np
    n,m=d['N'],d['I']
    def vector(key,size):
        v=sol[key]
        require(len(v)==size,'vector length')
        return [real(a) for a in v]
    x=vector('x_units',m);s=vector('s_units',n);y=vector('y_units',n)
    gamma=real(sol['gamma_units'])
    require(len(sol['z'])==n,'scenario count')
    z=[binary(v) for v in sol['z']]
    # The bounded nonnegative simplex has recession cone {0}; 11d,e uniquely fix u,w.
    require(sol.get('u_w_encoding')=='u[j,i]=z[j]*x[i]; w[j,i]=(1-z[j])*x[i]','perspective encoding')
    require(min(x)>=0 and sum(x)<=d['B_units'],'procurement bounds')
    value=real(sol.get('bar_y_units',sum(x)))
    require(value>=max(d['ell1_units'],sum(x)),'11b epigraph')
    require(gamma>=0 and min(s)>=0 and max(y)<=0,'11h sign')
    require(all(a+gamma<=b for a,b in zip(y,s)),'11f shortfall')
    eps=F(d['epsilon_numerator'],d['epsilon_denominator'])
    require(n-sum(z)<=int(n*eps)-int(d['theta_units']>0),'11g count')
    require(n*(d['theta_units']-eps*gamma)<=sum(y),'11c risk')
    require(all(z[j] or s[j]==0 for j in range(n)),'inactive perspective')
    with gzip.open(images/'training.npy.gz','rb') as src:
        raw=src.read(n*m*4+4096)
    require(hashlib.sha256(raw).hexdigest()==d['training_sha256'],'training digest')
    obs=np.load(io.BytesIO(raw),allow_pickle=False)
    require(obs.shape==(n,m) and obs.dtype.kind=='i' and obs.dtype.itemsize<=4,'training layout')
    # Compare exact integer parts and ordinal ranks of exact fractional residues.
    # No common-denominator overflow even when thousands of fractions are unrelated.
    require(max(s)<=d['B_units']+2**31,'implied slack ceiling')
    xf=[v-int(v) for v in x];sf=[v-int(v) for v in s]
    rank={v:j for j,v in enumerate(sorted(set(xf+sf)))}
    xi=np.asarray([int(v) for v in x],dtype=np.int64)
    si=np.asarray([int(v) for v in s],dtype=np.int64)
    xr=np.asarray([rank[v] for v in xf]);sr=np.asarray([rank[v] for v in sf])
    active=np.flatnonzero(z)
    for j in range(0,len(active),1500):
        idx=active[j:j+1500]
        delta=xi-obs[idx]-si[idx,None]
        require(not np.any((delta<0)|((delta==0)&(xr<sr[idx,None]))),'11f perspective observation')
    return value,dict(scenarios=n,items=m,active=len(active),nonintegral_x=sum(v.denominator!=1 for v in x),nonintegral_s=sum(v.denominator!=1 for v in s))
