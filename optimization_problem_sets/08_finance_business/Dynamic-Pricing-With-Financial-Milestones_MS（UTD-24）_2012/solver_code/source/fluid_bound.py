"""Full-policy dual upper bound, verified in rational arithmetic."""
import json
from fractions import Fraction as F
from pathlib import Path


def evaluate(data, multipliers):
    times=sorted({0,*data['sales_target_times'],*data['revenue_target_times'],data['T']}); n=len(times)-1
    eta=multipliers[0];a=multipliers[1:1+n];b=multipliers[1+n:]
    if (data['F']['family']!='uniform' or eta<0 or len(a)!=n or len(b)!=n or
            not all(0<=x<=y for x,y in zip(a,data['beta_1'])) or
            not all(0<=x<=y for x,y in zip(b,data['beta_2']))):
        raise ValueError('Invalid certificate or demand model')
    value=eta*data['C']-sum(x*y for x,y in zip(a,data['xi'][1:]))-sum(x*y for x,y in zip(b,data['zeta'][1:]))
    qty=rev=0;qty_slack=[];rev_slack=[]
    for i in range(n):
        multiplier=(1+sum(b[i:]))*data['p_bar']
        slope=multiplier+sum(a[i:])-eta
        fraction=max(0,min(1,slope/(2*multiplier)))
        exposure=(times[i+1]-times[i])*data['Lambda']
        value+=exposure*(slope*fraction-multiplier*fraction**2)
        qty+=exposure*fraction
        rev+=exposure*data['p_bar']*fraction*(1-fraction)
        qty_slack.append(qty-data['xi'][i+1]);rev_slack.append(rev-data['zeta'][i+1])
    return value,[data['C']-qty,*qty_slack,*rev_slack]


def propose_and_verify(data):
    from scipy.optimize import minimize
    n=len(data['beta_1'])
    proposal={k:(list(map(float,v)) if isinstance(v,list) else float(v) if isinstance(v,(int,F)) else v)
              for k,v in data.items() if k in ('C','F','Lambda','p_bar','beta_1','beta_2','xi','zeta','sales_target_times','revenue_target_times','T')}
    bounds=[(0,None),*[(0,float(x)) for x in data['beta_1']+data['beta_2']]]
    x0=[float(data['p_bar']),*[0.]*(2*n)]
    res=minimize(lambda x:evaluate(proposal,list(x)),x0,jac=True,method='L-BFGS-B',bounds=bounds,
                 options={'maxiter':3000,'ftol':1e-14,'gtol':1e-9})
    fixed=[F(str(max(0,float(x)))).limit_denominator(10**9) for x in res.x]
    for i,cap in enumerate(data['beta_1']+data['beta_2'],1): fixed[i]=min(fixed[i],F(cap))
    value,_=evaluate(data,fixed)
    return dict(capacity_multiplier=str(fixed[0]),sales_multipliers=list(map(str,fixed[1:n+1])),
                revenue_multipliers=list(map(str,fixed[n+1:])),proven_upper=str(value),display=float(value))


if __name__=='__main__':
    import argparse,hashlib,time
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path);ap.add_argument('output',type=Path)
    args=ap.parse_args();start=time.perf_counter();raw=args.input.read_bytes()
    data=json.loads(raw,parse_float=F);r=propose_and_verify(data)
    r.update(input_sha256=hashlib.sha256(raw).hexdigest(),instance_id=data['metadata']['instance_id'],
             host_seconds=time.perf_counter()-start)
    with args.output.open('x',encoding='utf8') as f:json.dump(r,f,indent=2)
