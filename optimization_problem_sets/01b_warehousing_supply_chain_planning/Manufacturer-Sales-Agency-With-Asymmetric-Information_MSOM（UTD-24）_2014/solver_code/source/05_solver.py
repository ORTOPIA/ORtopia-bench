"""Exact real-line optimizer via the page-30 characterization, with rigorous Arb numerical enclosures."""
from pathlib import Path
from decimal import Decimal
import argparse
import hashlib
import json
import time
from flint import arb, acb, ctx

PLACES=12
def bound(x):
    if not x.is_finite():raise ArithmeticError('Nonfinite enclosure')
    base=10**PLACES
    return {'lower_integer':int((x.lower()*base).lower().floor().unique_fmpz()),
            'upper_integer':int((x.upper()*base).upper().ceil().unique_fmpz()),
            'decimal_places':PLACES}
def val(x):return arb(str(x))
def digest(raw):return hashlib.sha256(raw).hexdigest()

class Contract:
    def __init__(self,data,deadline):
        self.deadline=deadline
        p,c,w,self.theta,v,noise,self.k=[val(data[n]) for n in ('p','c','wholesale_price','theta','market_variance','signal_noise_variance','k')]
        if not (p>w and w>c and c>0 and v>0 and noise>0 and self.k>0):raise ValueError('Invalid primitive domain')
        if data['reservation_payoff']!=0 or data['normal_cdf']!='standard_normal_cdf' or data['normal_pdf']!='standard_normal_pdf':
            raise ValueError('Unsupported source distribution or reservation payoff')
        self.a=w-c;self.s=(v+noise).sqrt();self.lam=v/(v+noise);self.A=self.lam*self.s
        self.root2=arb(2).sqrt();self.norm=(2*arb.pi()).sqrt()
        self.q0=self.root2*(2*(p-w)/p-1).erfinv()/(1/v+1/noise).sqrt()
        self.C=self.a*(self.theta+self.q0)
        self.lo,self.hi=self.cutoff()
    def guard(self):
        if time.monotonic()>self.deadline:raise TimeoutError('Arithmetic wall budget reached')
    def raw(self,z):
        # Entire continuation; survival/pdf = sqrt(2*pi) exp(z^2/2) erfc(z/sqrt(2))/2.
        return self.a-self.A/self.k*(z/self.root2).erfc()*self.norm*(z*z/2).exp()/2
    def cutoff(self):
        lo,hi=arb(-2),arb(2)
        while not self.raw(lo)<0:self.guard();lo*=2
        while not self.raw(hi)>0:self.guard();hi*=2
        for _ in range(85):
            m=(lo+hi)/2;g=self.raw(m)
            if g>0:hi=m
            elif g<0:lo=m
            else:
                quarter=(hi-lo)/4
                nl,nh=m-quarter,m+quarter
                if self.raw(nl)<0 and self.raw(nh)>0:lo,hi=nl,nh
                else:break
        return lo,hi
    def integral(self,start,end,power):
        if start==end:return arb(0)
        def function(z,analytic):
            self.guard()
            score=self.raw(z)
            if power==1:return score
            return score**2*(-z*z/2).exp()/self.norm
        # Both integrands are entire on this branch. All square roots in the constants are positive real roots.
        result=acb.integral(function,start,end,abs_tol=arb('1e-20'),rel_tol=arb('1e-20'),eval_limit=20000)
        if not result.is_finite() or not result.imag.contains(0):raise ArithmeticError('Complex quadrature failed to enclose real integral')
        return result.real
    def objective(self):
        right=self.hi+9 if self.hi>3 else arb(12)
        zero_one=arb(1,1)/2
        small_gap=(self.hi-self.lo)*self.a**2/self.norm
        tail=self.a**2*(right/self.root2).erfc()/2
        finite=self.integral(self.hi,right,2)
        return self.C+self.k*(finite+zero_one*(small_gap+tail))/2,{'right_endpoint':bound(right),
                'max_left_gap_contribution':bound(self.k*small_gap/2),'max_right_tail_contribution':bound(self.k*tail/2)}
    def evaluate(self,psi):
        t=(psi-self.theta)/self.s
        raw=self.raw(t)
        alpha=raw.max(arb(0))
        loose=self.a*(self.hi-self.lo)
        if t<=self.lo:primitive=arb(0)
        elif t>self.hi:primitive=self.integral(self.hi,t,1)+arb(1,1)*loose/2
        else:primitive=arb(1,1)*loose/2
        U=self.lam*self.s*primitive
        posterior=(1-self.lam)*self.theta+self.lam*psi
        beta=U-alpha*(self.q0+posterior+self.k*alpha/2)
        return {'commission':bound(alpha),'rent':bound(U),'salary':bound(beta),'effort':bound(self.k*alpha),'order':bound(self.q0+posterior+self.k*alpha)}

def solve(raw,time_limit):
    start=time.monotonic();ctx.prec=160
    data=json.loads(raw,parse_float=Decimal)
    m=Contract(data,start+time_limit);J,quadrature=m.objective()
    if not (J>m.C and J<m.C+m.k*m.a**2/2):raise ArithmeticError('Nondegenerate theoretical bound check failed')
    envelope=bound(J)
    if (envelope['upper_integer']-envelope['lower_integer'])>1000:raise ArithmeticError('Objective enclosure exceeds 1e-9')
    probes=[(m.theta-m.s*3),(m.theta+m.s*3),m.theta]
    return {'schema':'paper05-continuous-global-certificate-v1','status':'ANALYTIC_GLOBAL_OPTIMUM_CERTIFIED',
      'input_sha256':digest(raw),'instance_id':data['metadata']['instance_id'],'model_scope':'page_30_real_type_envelope',
      'objective_expression':'(w-c)*(q0+theta)+(k/2)*integral_{t0}^infinity phi(t)*(w-c-(A/k)*survival(t)/phi(t))^2 dt',
      'objective_enclosure':envelope,'commission_schedule':'max(0, w-c - (A/k)*survival(t)/phi(t)), t=(psi-theta)/s',
      'L':0,'global_certificate':'integrable pointwise strictly concave quadratic maximizer; all-type participation and finite lower primitives imply L>=0',
      'salary':'U(psi)-alpha(psi)*(q0+m(psi)+(k/2)*alpha(psi))','rent':'lambda*integral_{-infinity}^psi alpha(y)dy',
      'standardized_cutoff':bound(m.lo.union(m.hi)),'physical_cutoff':bound(m.theta+m.s*m.lo.union(m.hi)),
      'q0':bound(m.q0),'quadrature':quadrature,'policy_evaluations':[{'psi':bound(p),'values':m.evaluate(p)} for p in probes],
      'numeric_backend':'python-flint 0.9.0 Arb/Acb, 160-bit enclosing arithmetic','gurobi_calls':0,'wall_seconds':time.monotonic()-start}
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--instance',type=Path,required=True);parser.add_argument('--output',type=Path,required=True);parser.add_argument('--time-limit',type=float,default=3600)
    args=parser.parse_args()
    if not 0<args.time_limit<=3600:raise ValueError('Invalid wall limit')
    raw=args.instance.read_bytes();started=time.monotonic()
    result=solve(raw,args.time_limit)
    data = json.loads(raw)
    if 'profit_report_bands' in data:
        from publication_check import solve_profit_bands
        result = solve_profit_bands(raw,result,Contract,started,args.time_limit)
    elif 'report_tariff_bands' in data:
        import runpy
        fit_menu=runpy.run_path(str(Path(__file__).with_name('publication_check.py')))['fit_menu']
        result=fit_menu(raw,result,args.time_limit-(time.monotonic()-started))
    with args.output.open('x',encoding='utf8') as f:json.dump(result,f,allow_nan=False,indent=2)
if __name__=='__main__':main()
