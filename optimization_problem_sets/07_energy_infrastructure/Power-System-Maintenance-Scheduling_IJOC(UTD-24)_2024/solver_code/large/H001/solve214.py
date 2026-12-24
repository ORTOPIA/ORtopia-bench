from frozen101 import *
import itertools as it, math
import outages214 as original
pid='P0214';start=time.perf_counter()
d,a=load(pid)
K=d['scenarios'];H=d['components']
assert H==10 and d['periods']==3 and d['generators']==5 and d['generator_failure_limit']==d['line_failure_limit']==1
assert d['probability_denominator']==100 and d['required_reliability_percent']==80
assert np.all(np.diff(a['risk'].astype(int),axis=1)>0)
assert a['loss'].dtype==a['reserve'].dtype==np.uint8 and a['period'].max()<4
assert 510*K<2**31 and a['asset'].max()<10
# Certified integer risk count using two independent 5-component polynomials.
part=[]
for offset in (0,5):
 count=[]
 for choices in it.product(range(4),repeat=5):
  q=[int(a['risk'][offset+h,min(v,2)]) for h,v in enumerate(choices)]
  count.append(math.prod(100-r for r in q)+sum(r*math.prod(100-y for j,y in enumerate(q) if j!=i)for i,r in enumerate(q)))
 part.append(np.asarray(count,dtype=object))
admissible=(part[0][:,None]*part[1][None,:]*100>=80*100**10).reshape((4,)*H)
assert np.array_equal(admissible,~original.risk_table(d,a)[np.ix_(*([[0,1,2,2]]*H))])
# Group all scenarios by the sorted set of their four components.
assets=a['asset'].reshape(-1,4);ids=np.argsort(assets,axis=1)
z=np.take_along_axis(assets,ids,axis=1)
assert np.all(z[:,1:]>z[:,:-1])
keys=z@np.array([1000,100,10,1]);srt=np.argsort(keys,kind='stable')
starts=np.r_[0,np.flatnonzero(np.diff(keys[srt]))+1,K]
states=np.array(list(it.product(range(4),repeat=4)),dtype=np.uint8)
# mask bits are in the original two-corridor order.
matches=(states[:,None,:]==states[None,:,:]).astype(np.uint8)
periods=np.take_along_axis(a['period'].reshape(-1,4),ids,axis=1)@np.array([64,16,4,1],dtype=np.int32)
perms=np.array(list(it.permutations(range(4))),dtype=np.int16)
pc=perms@np.array([64,16,4,1])
table=np.full(256,-1,dtype=np.int16);table[pc]=np.arange(24)
idx=table[ids@np.array([64,16,4,1])]*256+periods
assert idx.min()>=0
look=(matches.astype('i2')@((1<<perms).T)).transpose(2,1,0).reshape(6144,256)
cost=np.zeros((4,)*H,dtype=np.int32)
masks=np.arange(16,dtype=np.int16)[None,:]
for l,r in zip(starts,starts[1:]):
 take=srt[l:r];k=tuple(map(int,z[take[0]]))
 L=a['loss'][take].reshape(-1,4).astype('i2');R=a['reserve'][take].astype('i2')
 bit=[((masks>>j)&1)*L[:,j,None] for j in range(4)]
 local=np.maximum(0,np.maximum(bit[0]+bit[1]-R[:,0,None],bit[2]+bit[3]-R[:,1,None]))
 v=local[np.arange(r-l)[:,None],look[idx[take]]].sum(axis=0,dtype=np.int32)
 cost+=v.reshape(tuple(4 if j in k else 1 for j in range(H)))
# Integer *thirds* screen. Rounded coefficients are never used to certify a winner.
c3=np.rint(a['scheduled_cost']*3).astype('i8')
total=cost.astype('i8')*3
for h in range(H):total+=(K*c3[h]).reshape((1,)*h+(4,)+(1,)*(H-h-1))
dist=max(abs(F(float(v))-F(int(w),3))for v,w in zip(a['scheduled_cost'].flat,c3.flat))
assert 2*H*dist<F(1,3*K)
small=int(total[admissible].min())
ties=np.argwhere(admissible&(total==small))
def exact(t):
 return sum(F(float(a['scheduled_cost'][j,i]))for j,i in enumerate(t))+F(int(cost[tuple(t)]),K)
best,chosen=min((exact(t),tuple(map(int,t)))for t in ties)
when=np.array(chosen)
res=original.emergency(a,when)
assert res.sum()==cost[chosen]
for test in np.random.default_rng(812).integers(0,4,(12,10)):
 assert original.emergency(a,test).sum()==cost[tuple(test)]
rec=dict(method='Complete 4^10 enumeration with exact integer recourse tables per four-asset subset and exact rational tie resolution',lower=float(best),upper=float(best),exact_optimum=str(best),proved=True,feasible_schedules=int(admissible.sum()),all_schedules=4**10,chosen=chosen,scenarios=K,aggregate_emergency=int(res.sum()),groups=len(starts)-1,minimum_integer_cost=small,screen_ties=len(ties),max_rounding_error_per_term=str(dist),integer_cost_sha256=sha(total.tobytes()),runtime=time.perf_counter()-start)
print(rec)
save(pid,d,a,dict(selection=np.eye(4)[when],reserve_cost=res.astype(float)),rec)
