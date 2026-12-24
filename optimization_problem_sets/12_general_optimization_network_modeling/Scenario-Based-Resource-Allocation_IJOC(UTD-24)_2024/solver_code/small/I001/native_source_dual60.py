from fractions import Fraction as F
import math
import numpy as np
from scipy.optimize import linprog

def solve60(d):
 n=d['num_items'];S=d['num_scenarios'];K=d['num_cuts_by_scenario']; b,c=d['b'],d['c'];cash,theta=d['d'],d['theta']; a=d['tau_5'];u=d['u_hat'];t=d['tau_2']; cr=[[sum(-w*ui-v+z for w,ui,v,z in zip(a[s][k],u[s],d['tau_7_diag'][s][k],d['tau_8_diag'][s][k]))for k in range(K[s])]for s in range(S)]
 M=[];h=[]
 for s in range(S):
  for k in range(K[s]):
   v=list(a[s][k])+[-t[s][k]]+[0]*S;v[n+1+s]=-1;M.append(v);h.append(-cr[s][k])
 res=linprog(np.array([-v for v in b]+[theta]+[1]*S,float),A_ub=np.array(M,float),b_ub=np.array(h,float),A_eq=np.array([list(c)+[0]*(S+1)],float),b_eq=[float(cash)],bounds=[(0,None)]*(n+1)+[(None,None)]*S,method='highs');assert res.success
 fr=lambda x:F(str(float(x)))
 xx=[max(F(0),fr(q)) for q in res.x[:n]];scale=cash/sum(c[i]*xx[i] for i in range(n));xx=[v*scale for v in xx];bb=max(0,fr(res.x[n]));rho=[max(cr[s][k]-t[s][k]*bb+sum(w*v for w,v in zip(a[s][k],xx)) for k in range(K[s]))for s in range(S)]
 U=-sum(w*v for w,v in zip(b,xx))+theta*bb+sum(rho)
 raw=iter(-res.ineqlin.marginals);pi=[]
 for s in range(S):
  line=[max(0,fr(next(raw))) for k in range(K[s])]; assert sum(line)>0
  pi.append([v/sum(line) for v in line])
 calc_beta=lambda:theta-sum(pi[s][k]*t[s][k] for s in range(S) for k in range(K[s]))
 deficit=calc_beta()
 if deficit<0:
  choice=[min(range(K[s]),key=lambda k:t[s][k]) for s in range(S)]; broad=theta-sum(t[s][choice[s]] for s in range(S));assert broad>0;mix=-deficit/(broad-deficit)
  pi=[[(1-mix)*p+mix*(k==choice[s]) for k,p in enumerate(line)] for s,line in enumerate(pi)]
 assert calc_beta()>=0 and all(sum(line)==1 and min(line)>=0 for line in pi)
 red=[sum(pi[s][k]*a[s][k][i] for s in range(S) for k in range(K[s]))-b[i] for i in range(n)]
 lam=min(v/q for v,q in zip(red,c));assert min(v-lam*q for v,q in zip(red,c))>=0
 L=lam*cash+sum(pi[s][k]*cr[s][k] for s in range(S) for k in range(K[s]));assert 0<=U-L<F('0.000001')
 return math.nextafter(float(L),-math.inf),math.nextafter(float(U),math.inf)
