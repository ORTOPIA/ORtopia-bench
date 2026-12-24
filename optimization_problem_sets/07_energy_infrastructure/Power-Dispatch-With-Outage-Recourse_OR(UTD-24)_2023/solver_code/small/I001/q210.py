import os,sys,itertools,math,json
from pathlib import Path
from fractions import Fraction as F
n,p,o,dur=sys.argv[1:5]
data=json.loads(Path(p).read_bytes(),parse_float=F)
ub=data['upper'];D=data['demand'];C=D-ub[2];Q=data['shortage_quadratic'];B=data['shortage_linear']
assert len(ub)==3 and data['outages']==[0]and data['responder']==2 and min(data['quadratic'])>0 and min(Q,B)>0
rows=[]
for shortage in (False,True):
 l=[F(0)]*3;h=ub[:];q=data['quadratic'][:];b=data['linear'][:]
 if shortage:h[1]=min(h[1],C);q[1]+=Q;b[1]-=2*C*Q+B
 else:l[1]=max(l[1],C)
 if any(a>z for a,z in zip(l,h)):continue
 for mask in itertools.product(range(3),repeat=3):
  x=[(l[j]if a==0 else h[j])if a!=2 else None for j,a in enumerate(mask)]
  free=[i for i,v in enumerate(x)if v is None]
  if free:
   lam=(D-sum(v for v in x if v!=None)+sum(b[j]/(2*q[j])for j in free))/sum(1/(2*q[j])for j in free)
   for i in free:x[i]=(lam-b[i])/(2*q[i])
  if sum(x)!=D or not all(a<=xi<=z for a,xi,z in zip(l,x,h)):continue
  s=max(F(0),C-x[1]);z=D-x[1]-s
  assert 0<=z<=ub[2] and s>=0
  v=sum(c*y*y+k*y for c,k,y in zip(data['quadratic'],data['linear'],x))+Q*s*s+B*s
  rows.append((v,x,z,s))
value,x,z,s=min(rows)
ans=dict(base=list(map(float,x)),states=[dict(outage=0,generation=[0,float(x[1]),float(z)],delta=float(z-x[2]),shortage=float(s))])
Path('decision.json').write_text(json.dumps(ans))
Path('proof.json').write_text(json.dumps(dict(candidates=rows,base=x,shortage=s,response=z-x[2],opt=value),default=str))
Path(o).write_text(json.dumps(dict(lower_bound=str(value),upper_bound=str(value),optimal_value_exact=str(value),objective=float(value),global_proof=True,method='Eliminate nonnegative shortage with increasing penalty, enumerate both convex pieces and every box face with exact rational KKT.')))
print('exact',float(value))

