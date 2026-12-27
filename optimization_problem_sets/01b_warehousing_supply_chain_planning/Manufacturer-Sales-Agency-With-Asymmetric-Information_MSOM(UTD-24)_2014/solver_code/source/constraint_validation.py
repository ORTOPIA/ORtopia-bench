"""Independent formulas in original signal units and mpmath, without importing either producer."""
from decimal import Decimal
from pathlib import Path
import argparse
import hashlib
import json
import time
import mpmath as m

def require(ok,msg):
    if not ok:raise ValueError(msg)
def pair(cert):
    require(set(cert)=={'lower_integer','upper_integer','decimal_places'} and all(type(v) is int for v in cert.values()), 'Malformed finite enclosure')
    require(cert['decimal_places']==12 and 0<=cert['upper_integer']-cert['lower_integer']<=1000,'Enclosure exceeds 1e-9')
    return tuple(m.mpf(cert[k])/(10**cert['decimal_places']) for k in ['lower_integer','upper_integer'])
def enclosed(val,enc):
    l,r=pair(enc);require(l<=val<=r,'Independent reference outside certified interval')
def calc(data):
    P=lambda key:m.mpf(str(data[key]))
    p,w,c,theta,v,wv,k=[P(key) for key in ['p','wholesale_price','c','theta','market_variance','signal_noise_variance','k']]
    require(p>w>c>0 and k>0 and v>0 and wv>0,'Source domain')
    lam=v/(v+wv);s=m.sqrt(v+wv);a=w-c
    norm=m.sqrt(2*m.pi);rt2=m.sqrt(2)
    phi=lambda z:m.exp(-z*z/2)/norm
    Phi=lambda z:m.erfc(-z/rt2)/2
    sf=lambda z:m.erfc(z/rt2)/2
    mpsi=lambda psi:theta+lam*(psi-theta)
    density=lambda psi:phi((psi-theta)/s)/s
    survival=lambda psi:sf((psi-theta)/s)
    q0=m.erfinv(2*(p-w)/p-1)*m.sqrt(2/(1/v+1/wv))
    def alpha(psi):
        return max(0,a-lam*survival(psi)/(k*density(psi)))
    def residual(psi):
        return k*a*density(psi)-lam*survival(psi)
    l,r=theta-2*s,theta+2*s
    while residual(l)>0:l-=2*s
    while residual(r)<0:r+=2*s
    for _ in range(145):
        mid=(l+r)/2
        if residual(mid)<0:l=mid
        else:r=mid
    physical=(l+r)/2;t0=(physical-theta)/s
    return locals()

def verify(raw,result):
    started=time.monotonic();m.mp.dps=52
    data=json.loads(raw,parse_float=Decimal)
    require(result['input_sha256']==hashlib.sha256(raw).hexdigest() and result['instance_id']==data['metadata']['instance_id'],'Input binding')
    explicit=(result.get('schema')=='P0474.solution.v1' and data.get('metadata',{}).get('fixed_continuous_model') is True
              and 'report_tariff_bands' not in data and 'profit_report_bands' not in data)
    require(result['status']==('optimal' if explicit else 'ANALYTIC_GLOBAL_OPTIMUM_CERTIFIED') and result['L']==0,
            'Missing continuous contract status or nonzero rent constant')
    h=calc(data)
    a,lam,k,s,q0,theta,physical,t0,alpha,dens,surv,Phi,phi,mpsi=[h[x] for x in ['a','lam','k','s','q0','theta','physical','t0','alpha','density','survival','Phi','phi','mpsi']]
    require(data['normal_cdf']=='standard_normal_cdf' and data['normal_pdf']=='standard_normal_pdf' and data['reservation_payoff']==0,'distribution')
    v,wv=h['v'],h['wv']
    derived=data['derived']
    def same_number(got,want):
        require(abs(m.mpf(str(got))-want)<=m.mpf('3e-14')*(1+abs(want)),'Derived input cache disagrees')
    for key,val in {'h':1/v,'h_tilde':1/wv,'q_0':q0,'signal_standard_deviation':s,'signal_weight':lam,'wholesale_margin':a,'A':lam*s}.items():
        same_number(derived[key],val)
    for key,identifier,values in [('posterior_mean','affine',{'slope':lam,'intercept':(1-lam)*theta}),('signal_density','normal_density',{'mean':theta,'standard_deviation':s}),('signal_survival','normal_survival',{'mean':theta,'standard_deviation':s})]:
        desc=derived[key];require(set(desc)=={'evaluator',*values} and desc['evaluator']==identifier,'Evaluator layout')
        for n,v in values.items():same_number(desc[n],v)
    expected_rules={
        'schema': 'paper05-continuous-global-certificate-v1',
        'model_scope': 'page_30_real_type_envelope',
        'commission_schedule': 'max(0, w-c - (A/k)*survival(t)/phi(t)), t=(psi-theta)/s',
        'salary': 'U(psi)-alpha(psi)*(q0+m(psi)+(k/2)*alpha(psi))',
        'rent': 'lambda*integral_{-infinity}^psi alpha(y)dy',
        'objective_expression': '(w-c)*(q0+theta)+(k/2)*integral_{t0}^infinity phi(t)*(w-c-(A/k)*survival(t)/phi(t))^2 dt'
    }
    if explicit:
        require(result['model_scope']=='fixed_wholesale_price_continuous_real_line' and type(result['L']) is int
                and result['salary']=='rent(psi)-alpha(psi)*(q0+m(psi)+k*alpha(psi)/2)'
                and result['rent']=='L+lambda*integral(alpha(y),y,-inf,psi)'
                and result['objective_expression']=='a*(theta+q0)-L+integral((k*a*alpha(psi)-k*alpha(psi)^2/2)*f(psi)-lambda*S(psi)*alpha(psi),psi,-inf,inf)',
                'Unrecognized whole-line rent, salary or objective')
        rule=result['commission_schedule']
        require(rule['domain']=='R' and rule['variable']=='psi' and rule['z']=='(psi-theta)/s'
                and rule['formula']=='max(0,a-A*(1-Phi(z))/(k*phi(z)))','Unrecognized commission function')
        for key,target in dict(a=a,A=lam*s,k=k,theta=theta,s=s,**{'lambda':lam}).items():
            same_number(rule[key],target)
        for key,target in dict(physical_cutoff=physical,standardized_cutoff=t0,q0=q0).items():
            same_number(result[key],target)
    else:
        for field,expression in expected_rules.items():
            require(result[field]==expression, 'Unrecognized contract representation: '+field)
        require(type(result['L']) is int and len(result['policy_evaluations'])==3, 'Expected zero rent constant and three signal probes')
        enclosed(physical,result['physical_cutoff']);enclosed(t0,result['standardized_cutoff']);enclosed(q0,result['q0'])
    require(result['physical_cutoff']!=result['standardized_cutoff'] or abs(physical-t0)<m.mpf('1e-12'),'Unit conversion missing')
    C=a*(q0+theta)
    def original_integrand(x,commission):
        return (k*a*commission-k*commission**2/2)*dens(x)-lam*surv(x)*commission
    end=theta+15*s
    # Direct source integrand with dpsi; the omitted nonnegative optimal contribution
    # is below ka^2*Phi(-15)/2 for these instances, far below the printed enclosure precision.
    points=sorted({physical,end,*[theta+s*z for z in (0,2,5,9) if physical<theta+s*z<end]})
    ref=C+m.quad(lambda x:original_integrand(x,alpha(x)),points)
    if explicit:
        bounds=result['objective_enclosure']
        lo,hi=(m.mpf(str(bounds[key])) for key in ('lower','upper'))
        require(lo<=ref<=hi and hi-lo<=m.mpf('1e-9'),'Objective outside submitted interval')
    else:
        enclosed(ref,result['objective_enclosure'])
    require(m.mpf(0)<ref-C<k*a*a/2,'Objective universal bounds')
    witness=lambda x:a*Phi((x-theta)/s)
    def witness_U(x):
        z=(x-theta)/s
        return lam*a*s*(z*Phi(z)+phi(z))
    witness_value=C+k*a*a/3-lam*a*s/m.sqrt(m.pi)
    witness_direct=C+m.quad(lambda x:original_integrand(x,witness(x)),[theta-14*s,theta-5*s,theta,theta+5*s,theta+14*s])
    require(abs(witness_direct-witness_value)<m.mpf('1e-36') and witness_value<ref,'Nonconstant witness objective')
    for x,y in [(theta-s,theta+s),(theta+s,theta-s)]:
        require(witness_U(x)>witness_U(y)+lam*witness(y)*(x-y),'IC witness gap')
    require(h['residual'](physical-s)<0<h['residual'](physical+s) and alpha(physical-s)==0 and alpha(physical+s)>0,'Threshold / active slack conditions')
    if explicit:
        # Verify the submitted analytic rule on its full domain above and
        # cross-check all submitted numerical probes, including the three required.
        probes=result['policy_evaluations']
        require(isinstance(probes,list) and {-3,0,3}<={r['z'] for r in probes},'Missing reference signal probes')
        zs=[m.mpf(str(r['z'])) for r in probes]
    else:
        zs=[-3,3,0]
    for z,obs in zip(zs,result['policy_evaluations'],strict=True):
        x=theta+z*s;al=alpha(x);rent=0 if x<physical else lam*m.quad(alpha,[physical,x])
        salary=rent-al*(q0+mpsi(x)+k*al/2)
        if explicit:
            order=q0+mpsi(x)+k*al
            for key,val in dict(psi=x,alpha=al,rent=rent,salary=salary,effort=k*al,order=order,payment=al*order+salary).items():
                same_number(obs[key],val)
            continue
        enclosed(x,obs['psi']);out=obs['values']
        for term,value in [('commission',al),('rent',rent),('salary',salary),('effort',k*al),('order',q0+mpsi(x)+k*al)]:enclosed(value,out[term])
    return {'passed':True,'instance_id':result['instance_id'],'independent_objective_reference':m.nstr(ref,36),
            'witness_objective':m.nstr(witness_value,32),'witness_direct_residual':m.nstr(abs(witness_direct-witness_value),8),
            'independent_excluded_normal_tail_bound':m.nstr(k*a*a*h['sf'](15)/2,10),
            'source_fixed_whole_real_line':True,'active_and_slack_regions':True,'all_20_input_fields_checked':True,
            'numeric_reference_backend':'mpmath high-precision unstandardized source objective','checker_wall_seconds':time.monotonic()-started}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--instance',type=Path,required=True);ap.add_argument('--solution',type=Path,required=True);ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args()
    raw=args.instance.read_bytes();submission=json.loads(args.solution.read_bytes())
    data = json.loads(raw)
    if 'profit_report_bands' in data:
        from publication_check import check_profit_bands
        result = check_profit_bands(raw,submission,verify(raw,submission['continuous_certificate']))
    elif 'report_tariff_bands' in data:
        import runpy
        check_menu=runpy.run_path(str(Path(__file__).with_name('publication_check.py')))['check_menu']
        result=check_menu(raw,submission,verify(raw,submission['continuous_certificate']))
    else:
        result=verify(raw,submission)
    with args.output.open('x',encoding='utf8') as f:json.dump(result,f,indent=2,allow_nan=False)
if __name__=='__main__':main()
