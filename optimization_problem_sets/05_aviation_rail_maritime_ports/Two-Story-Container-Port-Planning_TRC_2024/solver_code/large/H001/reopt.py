from primal import *
from scipy.sparse import csc_matrix,vstack
from scipy.optimize import milp,Bounds,LinearConstraint
from warnings import filterwarnings
filterwarnings('ignore')
def lp(s,sol,bb=True,ip=0):
 obj=np.maximum(0,end-end[I,sol[0]][:,None])*a['delay'][:,None]
 avail=(options//2>=rel[s,:,None])&(end<45)
 i,x=np.nonzero(avail)
 J=np.arange(len(i));L=np.ones(len(i),dtype=np.float64)
 E=csc_matrix((L,(i,J)),shape=(N,len(i)))
 mats=[];rhs=[];cons=[]
 for mode in range(4 if bb else 3):
  rows=[];cols=[];weights=[]
  for dt in range(3):
   f=durs[i,x%2]>dt;u=x[f]//2+dt
   if mode==3:u+=T*berths[i[f]]
   rows.append(u);cols.append(J[f]);vals=work[i[f],x[f]%2,dt]
   weights.append((vals if mode==0 else vals//2 if mode==1 else diff[i[f],x[f]%2,dt] if mode==2 else L[f]))
  mats.append(csc_matrix((np.concatenate(weights),(np.concatenate(rows),np.concatenate(cols))),shape=(T*(12 if mode==3 else 1),len(i))))
  rhs.append([cap,cap//2,np.full(T,5),np.ones(T*12)][mode])
 A=vstack(mats);u=np.concatenate(rhs);c=obj[i,x]
 m=linprog(c,A_ub=A,b_ub=u,A_eq=E,b_eq=np.ones(N),options={'threads':1})
 bestval=obj[I,sol[s]].sum();top=bestval;lim=ip
 for gap in [1.4,3.8,7.]:
  keep=(m.lower.marginals<=gap)
  if gap>2:keep|=(sol[s,i]==x)
  sl=milp(c[keep],integrality=1,bounds=Bounds(0,1),constraints=(LinearConstraint(E[:,keep],1,1),LinearConstraint(A.tocsc()[:,keep],-np.inf,u)),options={'threads':1,'time_limit':ip,'mip_rel_gap':.0015})
  if sl.x is not None and sl.fun<bestval:
   take=np.flatnonzero(keep)[sl.x>.5]
   sol[s,i[take]]=x[take]
   bestval=sl.fun
   if bestval<=m.fun+15.:break
  elif sl.x is not None and top<=m.fun+7.:break
 return m.fun,top,bestval
if __name__=='__main__':
 start=time.perf_counter()
 dest=b/'again.npz'
 arr=np.load(b/'adapt.npz')['sol']
 lprev=total(arr)
 order=np.where(np.all(arr==sm,axis=1))[0]
 for ii,s in enumerate(order):
  v,obj,best=lp(s,arr,True,9.)
  print(ii,s,*np.round([v,obj,best,total(arr),time.perf_counter()-start],3),flush=True)
  if total(arr)<lprev-4 or ii==len(order)-1:
   lprev=total(arr)
   check(arr,'again%03d'%ii)
   np.savez(b/'pending2.npz',sol=arr)
   (b/'pending2.npz').replace(dest)
 for ii,s in enumerate(np.argsort(-a['prob'])+1):
  v,obj,best=lp(s,arr,True,3.)
  print(ii,s,*np.round([v,obj,best,total(arr),time.perf_counter()-start],3),flush=True)
  if total(arr)<lprev-1 or ii==127:
   lprev=total(arr)
   check(arr,'reopt%03d'%ii)
   np.savez(b/'pending2.npz',sol=arr);(b/'pending2.npz').replace(dest)
  if time.perf_counter()-start>2800:break
