from common import *
import treatment53 as mod
pid='P0053';d,a=load(pid);T=d['periods'];N=d['cap'];K=N.bit_length();n=a['n'];x=n+1;z=1./x
low=1+a['low']*(1-z)+1e-7;high=1+a['high']*(1-z)-1e-7
b=low.copy();r=np.ones_like(b)
priority=np.argsort(a['pop'])
for t in reversed(range(T)):
 h=high[t]if t==T-1 else np.minimum(high[t],b[t+1]+d['drop']-1e-7)
 assert np.min(h-low[t])>0
 if t==T-1:continue
 room=(h-low[t])[priority]
 extra=np.maximum(0,a['budget'][t]-1e-6-low[t].sum()-np.r_[0.,np.cumsum(room)[:-1]])
 b[t,priority]+=np.minimum(room,extra)
mat=mod.dynamics(d,a)
g=np.eye(6)[5]*d['lambda_D']+np.eye(6)[3]*d['lambda_A'];v=np.zeros(T)
for t in reversed(range(T-1)):
 v[t]=(g[4]-g[3])*d['delta']/d['mat'];g=mat.T@g+np.eye(6)[3]*d['lambda_A']
state=np.zeros((T,6));state[0]=a['initial']
for t in range(T-1):
 amount=(b[t].sum()-r[t]@n)*d['delta']/d['mat']
 state[t+1]=mat@state[t];state[t+1,3]-=amount;state[t+1,4]+=amount
bit=((x[:,None]>>np.arange(K))&1).astype('i4')
sol=dict(x=x,z=z,bit=bit,product=bit*z[:,None],fund=b,rate=r,state=state,excess=np.array([max(0,x.sum()-N)]))
report=mod.verify(d,a,sol);print(report);assert report['passed'] and state.min()>1.
assert v.max()<=0 and d['rmin']==1
lb=g@a['initial']+v@(a['budget']-n.sum())+d['lambda_Pop']*(a['pop']@a['low'].sum(0))+(d['lambda_pr']*a['prescription']+d['lambda_SVI']*a['svi'])@n
f=OUT/'fund53sol.npz';np.savez_compressed(f,**sol)
log(pid,float(np.floor(lb-20)),float(np.ceil(report['objective']+20)),False,'线性状态伴随递推消元，逆时序预算分摊','各周净治疗人数的目标系数全部非正。用每周预算上限和最低费率下界化各期成本，人口费用按最低必需拨款计。各县增设一个设施，费率为 1，按逆时间分配到 McCormick 允许区间。',verification=report,solution_sha256=sha(f.read_bytes()))
