"""Policy iteration on a scalar workload, evaluating each candidate without Monte Carlo."""
from pathlib import Path
from fractions import Fraction
import json,math,sys
import numpy as np
from scipy.special import erfcx
from scipy.optimize import minimize_scalar
D=Path(__file__).resolve().parent
T=json.loads((D/'instance.json').read_bytes())
f=lambda x:float(Fraction(x))
mu=f(T['mu']);a1,a2=[f(x)/mu for x in T['gamma']];da=a1-a2
variance=sum(f(z) for row in T['covariance'] for z in row)
scale=variance/(2*mu)
fine='--fine' in sys.argv
if fine:
    ticks=np.r_[np.arange(0,500001,200),np.arange(501000,2000001,1000),np.arange(2005000,8000001,5000),np.arange(8020000,20000001,20000),np.arange(20100000,40000001,100000)]
    cuts=ticks/1e6
else:cuts=np.r_[np.arange(0,801,2)/100,np.arange(810,1601,10)/100]
mids=(cuts[:-1]+cuts[1:])/2
def mill(x,a):return np.sqrt(np.pi/(2*a))*erfcx(x*np.sqrt(a/2))
def project(p):return np.clip(np.rint(np.array(p)*1e9),0,1e9).astype(np.int64)/1e9
def evaluate(p,update=False):
    a=a2+da*p;h=p*p+(1-p)**2
    l=cuts[:-1];r=cuts[1:];aa=a[:-1]
    step=np.exp(-aa*(r*r-l*l)/2)
    i0=mill(l,aa)-step*mill(r,aa)
    i2=(l-r*step+i0)/aa
    density=np.r_[1,np.cumprod(step)];tl=cuts[-1];tail=mill(tl,a[-1])
    j=(density[:-1]@(h[:-1]*i2)+density[-1]*h[-1]*(tl+tail)/a[-1])/(np.sqrt(np.pi/2)+density[:-1]@i0+density[-1]*tail)
    if not update:return float(j)
    def particular(i,x):return h[i]*x/a[i]+(h[i]/a[i]-j)*mill(x,a[i])
    w=particular(-1,tl);opt=np.empty_like(p)
    for i in reversed(range(len(mids))):
        x=mids[i];z=w-particular(i,r[i])
        vm=particular(i,x)+np.exp(a[i]*(x*x-r[i]**2)/2)*z
        opt[i]=np.clip(.5+da*vm/(4*x),0,1)
        w=particular(i,l[i])+step[i]*z
    opt[-1]=p[-1];assert abs(w-j*np.sqrt(np.pi/2))<1e-8
    return float(j),project(opt)
def flat(p):return p*p+(1-p)**2
def fixed(p):
    a=a2+da*p;return flat(p)/(a*(1+math.sqrt(a)))
pconst=minimize_scalar(fixed,bounds=(0,1),method='bounded',options={'xatol':1e-13}).x
pinf=minimize_scalar(lambda p:flat(p)/(a2+da*p),bounds=(0,1),method='bounded',options={'xatol':1e-13}).x
p=project(np.r_[np.full(len(mids),pconst),pinf]);history=[evaluate(p)*scale]
for _ in range(30):
    j,opt=evaluate(p,True);zz=evaluate(opt)
    if zz>=j-1e-14:break
    p=opt;history.append(zz*scale)
assert history[-1]<scale*fixed(.5)
policy=dict(workload='z=sum(x)/sqrt(sum(covariance)/(2*mu)); time tau=mu*t',cuts_microscale=np.rint(1e6*cuts).astype(int).tolist(),first_class_share_ppb=np.rint(1e9*p).astype(int).tolist(),negative_half_share_ppb=500000000,second_class='one minus first share; last bin extends to infinity')
(D/'solution.json').write_text(json.dumps(policy,separators=(',',':'))+'\n')
s=dict(grid='fine' if fine else 'coarse',unit='squared diffusion queue units',achieved_average=evaluate(p)*scale,half_split_cost=scale*fixed(.5),best_constant_share_first=float(pconst),best_constant_cost=scale*fixed(pconst),policy_iteration_costs=history,distinct_positive_shares=len(set(policy['first_class_share_ppb'])))
(D/'solver-stats.json').write_text(json.dumps(s,indent=2)+'\n');print(s)