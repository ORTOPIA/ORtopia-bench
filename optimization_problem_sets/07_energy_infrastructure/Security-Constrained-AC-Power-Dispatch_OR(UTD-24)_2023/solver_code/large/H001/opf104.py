from common import *
from scipy.optimize import minimize
pid='P0104';d,a=load(pid)
f=a['f'];t=a['t'];n=len(a['demand']);J=a['generator_bus']
assert min(a['y'].real)>0 and a['offline_branch'][0]<0 and a['offline_generator'][0]<0
C=(abs(a['y'])**2*a['vhi'][f]**2)/(4*a['y'].real*abs(a['tap'])**2)
cost=np.r_[a['c1'],a['c2']];limits=np.r_[a['kink'],a['pcap']-a['kink']]
G=np.tile(J,2);rank=np.argsort(cost)
p0=cost[rank[np.searchsorted(limits[rank].cumsum(),a['demand'].sum())]]
def fg(z):
 grad=a['demand'].copy()
 margin=cost-z[G];diff=z[f]-z[t]
 v=z@grad+np.minimum(margin,0.)@limits-C@(diff*diff/z[t])
 grad-=np.bincount(G,weights=limits*(margin<0),minlength=n)
 s=2*C*diff/z[t]
 grad-=np.bincount(f,weights=s,minlength=n)
 grad+=np.bincount(t,weights=s+C*(diff/z[t])**2,minlength=n)
 return -v,-grad
res=minimize(fg,np.full(n,p0),jac=True,method='L-BFGS-B',bounds=[(.1,10.)]*n,options=dict(maxiter=1000,ftol=1e-14))
z=res.x
print('start',-fg(np.full(n,p0))[0],'best',-fg(z)[0])
assert max(z)<=10. and min(z)>=.1
# review dual cost as exact rationals of binary data
Jz=list(map(F,z))
v=sum(x*F(y)for x,y in zip(Jz,a['demand']))
for i,k in enumerate(J):
 v+=F(a['kink'][i])*min(0,F(a['c1'][i])-Jz[k])+(F(a['pcap'][i])-F(a['kink'][i]))*min(0,F(a['c2'][i])-Jz[k])
def sq(x):return F(x.real)**2+F(x.imag)**2
for i,(r,s) in enumerate(zip(f,t)):
 v-=(Jz[r]-Jz[s])**2*sq(a['y'][i])*F(a['vhi'][r])**2/(4*Jz[s]*F(a['y'][i].real)*sq(a['tap'][i]))
lb=float(np.nextafter(float(v),-np.inf))
log(pid,lb,None,False,'以节点有功平衡定价，保留发电折线费用并按导纳和电压上限下界化支路损耗','每条线路两端功率和等于导纳实部乘电压差平方，利用首端电压上限对差价项配方。价格介于 0.1 和 10，低于失衡首档罚价 50。对偶目标用精确分数累加。',prices=z.tolist())
