from frozen101 import *
import clinic431 as m
from scipy.optimize import linear_sum_assignment
pid='P0431';d,a=load(pid)
z=a['service'];N,I,J=z.shape;T=d['horizon'];beta=d['beta']
rare=z.mean((1,2))>9
cost=z[rare].sum(0)
k=np.repeat(np.arange(J),a['type_count'])
i,t=linear_sum_assignment(cost[:,k])
ordr=k[t]
def test(o):
 base=np.zeros(N);y=[];et=[]
 for i,r in enumerate(o):
  m0=m.tail(base,beta)
  y.append(max(y[-1]if y else 0,int(np.ceil(m0+d['phi']/beta*np.sqrt(i)-a['tolerance'][r]))))
  while m.tail(np.maximum(0,base-y[-1]),beta)+d['phi']/beta*np.sqrt(i)>a['tolerance'][r]-1e-6:y[-1]+=1
  base=np.maximum(base,y[-1])+z[:,i,r]
 y=np.array(y)
 before,f=m.risks(d,a,o,y);et=np.sort(before,axis=0)[-int(np.ceil(N*beta))];et[0]=T
 sol=dict(order=o,times=y,eta=et,gamma0=np.maximum(f,T))
 print(rare.sum(),(cost[i0,o].sum()-rare.sum()*T)/(N*beta),m.verify(d,a,sol),y[-6:],np.round((f[~rare]-T).max(),2),np.round(m.tail(before-y,beta)+d['phi']/beta*np.sqrt(np.arange(I))-a['tolerance'][o],1)[-8:])
 return sol
i0=i;sol=test(ordr)

# All 585 high-load observations contribute with weight 1/(N beta).
S=1<<50
assert z.min()>4 and np.max(z)<16 and np.array_equal(np.rint(z*S),z*S)
zs=(z*S).astype('i8')
C=[[sum(map(int,col)) for col in zs[rare,i,:].T]for i in range(I)]
p=[0]*J
for _ in range(J):
 for i,r in enumerate(ordr):
  for j in range(J):p[j]=min(p[j],p[r]+C[i][j]-C[i][r])
assert all(p[j]-p[r]<=C[i][j]-C[i][r]for i,r in enumerate(ordr)for j in range(J))
u=zs[:,np.arange(I),ordr]
before=np.zeros(N,dtype='i8')
mass=F(str(beta))*N
assert rare.sum()<mass
for i,(h,r) in enumerate(zip(sol['times'],ordr)):
 before=np.maximum(before,int(h)*S)
 vals=np.sort(before)[::-1]
 k=int(mass)
 tail=(sum(map(int,vals[:k]))+(mass-k)*int(vals[k]))/mass/S-int(h)
 margin=F(float(a['tolerance'][r]))-tail
 assert margin>0 and margin**2>=i*(F(str(d['phi']))/F(str(beta)))**2
 before+=u[:,i]
assert np.array_equal(before[rare],u[rare].sum(1)) and before[~rare].max()<=T*S
assert before[rare].min()>T*S
opt=(F(sum(C[i][r]for i,r in enumerate(ordr)),S)-int(rare.sum())*T)/mass
save(pid,d,a,sol,dict(proved=True,lower=float(np.nextafter(float(opt),-np.inf)),upper=float(np.nextafter(float(opt),np.inf)),exact=str(opt),high_days=int(rare.sum()),prices=p))
