from fractions import Fraction as F
import itertools as it
from collections import Counter
import math

def solve(x):
 l=x['lambda_i'];d=x['d_ij'];s=x['S_tilde_lj'];I=x['I'];J=x['J']
 assert x['epsilon']>0 and x['q']==len(J)==7 and x['p']==9
 options=[]
 for choice in it.product(*[x['J_i'][i]for i in I]):
  setup=dict(zip(I,choice));bases={}
  for j in J:
   served=[i for i in I if setup[i]==j]
   q1=sum(l[i]*s[i][j]for i in served)
   b1=sum(l[i]*s[i][j]**2 for i in served)
   q2=sum(l[i]**2*s[i][j]**2 for i in served)
   b2=sum(l[i]**2*s[i][j]**3 for i in served)
   for a,b in x['D_j'][j]:
    if a in served and b in served:
     q2+=2*l[a]*l[b]*s[a][j]*s[b][j];b2+=2*l[a]*l[b]*s[b][j]*s[a][j]**2
   assert q1<1 and q2<4
   u1=F(b1,1-q1);u2=F(b2,4-q2)
   if u1<u2 or u1>x['bar_U_jm'][j]['1']or u2>x['bar_U_jm'][j]['2']or any(u1>x['bar_mu_ij_1'][i][j]for i in served):break
   bases[j]=(sum(l[i]*x['E_S_ij'][i][j] for i in served),sum(l[i]for i in served),u1,u2)
  else:
   flight=sum(l[i]*d[i][setup[i]]for i in I)/x['v']
   for doubles in it.combinations(J,2):
    if any(bases[j][0]>1+(j in doubles)-x['epsilon']for j in J):continue
    val=(flight+sum(w*(b+(0 if j in doubles else a))/2 for j,(_,w,a,b)in bases.items()))/sum(l.values())
    options.append((val,choice,doubles))
 best=min(options)
 return best
