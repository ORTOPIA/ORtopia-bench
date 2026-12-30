from exact25 import *
import numpy as np,gzip
from scipy.optimize import linear_sum_assignment,milp,LinearConstraint,Bounds
def solve_roster(x,D,r,m):
 n,k,d=data25(x);r=np.array(r)
 assert n>=m+sum(r)
 staff=x['people']
 elig=np.array([[int(j in row['regular_sites'])for j in range(k)]for row in staff],dtype=np.int64)
 diff=(D-x['center'])*800;lo=(diff+x['lower_at_center'])[:,:,None];up=(diff+x['upper_at_center'])[:,:,None]
 h=(r[None,:,None]+np.arange(0,m+1))*800
 cost=np.maximum(375*(up-h),250*(h-lo));marg=np.diff(cost,axis=2)+20000
 mm=marg.reshape(len(D),-1);idx=np.argsort(mm,kind='stable',axis=1)[:,:m];v=np.take_along_axis(mm,idx,axis=1)
 q=np.array([((idx//m==j)&(v<0)).sum(1) for j in range(k)]).T
 val=cost[:,:,0].sum(axis=1)+30000*m+np.minimum(0,v).sum(axis=1)
 sites=[j for j in range(k) if max(q[:,j])>0]
 ss=np.array([[int(j in sites and mask&(1<<sites.index(j))!=0)for j in range(k)] for mask in range(1,1<<len(sites))],dtype=int)
 H=(ss@elig.T>0).astype(int)
 rhs=(q@ss.T).max(0)
 eligible=[(i,j)for i in range(n)for j in range(k)if elig[i,j]]
 dim=n+len(eligible)
 c=np.ones(dim)
 c[:n]=0
 for t,(i,j) in enumerate(eligible):c[n+t]=int(j!=staff[i]['home'])
 M=np.pad(H,((0,0),(0,len(eligible))))
 A=np.zeros((k+n+1,dim));A[:n,:n]=np.eye(n);A[-1,:n]=1
 for t,(i,j) in enumerate(eligible):A[i,n+t]=1;A[n+j,n+t]=1
 b=np.r_[np.ones(n),r,m]
 ub=np.ones(dim)
 for a0,b0 in x['priority_pairs']:ub[b0]=0
 opt=milp(c,integrality=np.ones(dim),bounds=Bounds(np.zeros(dim),ub),constraints=[LinearConstraint(A,np.r_[np.zeros(n),r,m],b),LinearConstraint(M,rhs,np.inf)],options={'time_limit':40,'threads':1})
 print('solve',m,val.max(),r,opt.success,opt.fun,flush=True)
 if opt.x is None:return None
 assign=np.rint(opt.x).astype(int)
 assert (M@assign>=rhs).all() and (A@assign<=b).all() and (A[n:]@assign==b[n:]).all()
 regular=[-1]*n
 for t,(i,j) in enumerate(eligible):
  if assign[t+n]:regular[i]=j
 ids=np.where(assign[:n]>0)[0].tolist()
 calls=[];used=elig[ids]
 for part in q:
  J=np.repeat(np.arange(k),part)
  U=used[:,J]
  row,col=linear_sum_assignment(1-U)
  assert U[row,col].all()
  result=[-1]*m
  for i,j in zip(row,col):result[i]=int(J[j])
  calls.append(result)
 return dict(regular=regular,reserve=assign[:n].tolist(),calls=dict(columns=ids,rows=calls))
