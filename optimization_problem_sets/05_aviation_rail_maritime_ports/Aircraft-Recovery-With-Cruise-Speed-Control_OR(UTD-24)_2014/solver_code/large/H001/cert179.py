from util import *
import recover179 as m
import gurobipy as gp
from scipy import sparse
pid='P0179';d,a=load(pid);T,L,nxt=m.indices(d)
f=d['fuel_price']+d['carbon_price']*d['carbon_factor']
x=a['original_speed'];y=a['upper_speed'];c0,c1,c2,c3=a['coeff'].transpose(2,0,1)
W=a['delay_weight'][:,None];D=a['distance'][:,None];nc=a['noncruise'];delay=a['depart'][:,None]-a['scheduled'][:,None]+nc
def deriv(u):return f*(2*c0*u+c1-2*c2/u**3-3*c3/u**4)-W*(delay+D/u>0)/u**2
lo=x.copy();hi=y.copy()
for i in range(52):
 v=(lo+hi)/2;t=deriv(v)
 lo=np.where(t<0,v,lo);hi=np.where(t>=0,v,hi)
v=(lo+hi)/2
# price-active hinge weights valid in [0, W] even away from kinks
g=f*(2*c0*v+c1-2*c2/v**3-3*c3/v**4)
pen=np.where(abs(delay+D/v)<1.e-9,np.clip(g*v*v,0,W),W*(delay+D/v>0))
fuel=D*(c0*v**2+c1*v+c2/v**2+c3/v**3)
cost=f*fuel+pen*(delay+D/v)+np.minimum((x-v)*(g-pen/v**2)*D,(y-v)*(g-pen/v**2)*D)
ix=np.arange(L);typ=a['origin_type'];base=cost[ix,typ]
orig=m.baseline(a)
u=a['left'];w=a['right'];E=len(u);add=a['swap_cost'].sum(1)
for t in range(1,4):
 i=np.minimum(u+t*T,L-1);j=np.minimum(w+t*T,L-1);mask=u+t*T<L
 add+=mask*(cost[i,typ[w]]+cost[j,typ[u]]-base[i]-base[j])
keep=np.flatnonzero(add<0)
A=sparse.csr_matrix((np.ones(len(keep)*2),(np.r_[u[keep]%T,w[keep]%T],np.tile(np.arange(len(keep)),2))),shape=(T,len(keep)))
env=gp.Env(empty=True);env.setParam('OutputFlag',0);env.start()
md=gp.Model(env=env);md.Params.Threads=1;md.Params.Method=1
z=md.addMVar(len(keep),obj=add[keep]);rows=md.addMConstr(A,z,'<',np.ones(T));md.optimize();price=np.maximum(0,-rows.Pi)
dual=-price.sum()+np.minimum(0,add[keep]+A.T@price).sum()
lb=base.sum()-f*orig+dual
print(len(keep),'lower',lb,'independent',base.sum()-f*orig,flush=True)
np.save('price179.npy',price)
sel=keep[z.X>.99]
new=typ.copy()
for i,j in zip(u[sel],w[sel]):
 new[i+T::T]=typ[j];new[j+T::T]=typ[i]
sol=dict(assigned=new,velocity=v*(np.arange(3)==new[:,None]),dep_delay=np.zeros_like(v),integer_error=np.zeros(1),swaps=sel)
print(m.verify(d,a,sol))
est=m.verify(d,a,sol)
save(pid,d,a,sol if est['passed']else None,dict(lower=float(lb-.01),upper=est['objective']if est['passed']else None,exact=False,method='Convex support lines to per-flight fuel and weighted positive delay after setting departures as early as allowed. Price remaining pairwise swap matching by nonnegative aircraft multipliers.'))
