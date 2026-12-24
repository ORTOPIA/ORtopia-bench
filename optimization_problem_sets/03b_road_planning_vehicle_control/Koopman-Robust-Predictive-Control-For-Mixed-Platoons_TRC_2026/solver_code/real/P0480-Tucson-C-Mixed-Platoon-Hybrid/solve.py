import json,sys,time,os,hashlib,collections,math,itertools,csv,io,zipfile,urllib.request,statistics
from pathlib import Path
from fractions import Fraction as F
r=Path.home()/'optimization_runs'
def get(k):return json.loads(Path(k+'.json').read_bytes())
def h(p):
 with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def save(k,obj):
 t=Path(k+'.partial');t.write_text(json.dumps(obj,indent=2,ensure_ascii=False)+'\n');t.replace(k+'.json')

def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def inv(B):
 n=len(B);t=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(B)]
 for j in range(n):
  a=t[j][j];assert a>0
  t[j]=[q/a for q in t[j]]
  for i in range(n):
   if i!=j:
    z=t[i][j];t[i]=[q-z*v for q,v in zip(t[i],t[j])]
 return [row[n:] for row in t]
def common(M):
 b=math.lcm(*(x.denominator for row in M for x in row))
 return [[int(x*b) for x in row] for row in M],b
def affmul(B,a):
 A,m=common([a]);return [dot(row,A[0]) for row in B],m
def norm(P,d,a):
 v,m=affmul(P,a)
 return F(sum(map(abs,v)),d*m)
def lift(v,k,b):
 return list(v)+[F(1),max(F(0),v[3]-k*v[2]-b)]
def model(I):
 k,b=map(F,I['encoder']);Y=[list(map(F,z)) for z in I['offline']]
 Z=[lift(v[:4],k,b) for v in Y]
 D,s=common([x+v[4:] for x,v in zip(Z,Y)][:-1]);B,t=common(Z[1:])
 def gram(A,B):return [[dot(c,d) for d in zip(*B)] for c in zip(*A)]
 J=inv(gram(D,D));inv(gram(B,B))
 H,b0=common(J);P=[[s*dot(row,y) for y in H] for row in D]
 K=[[F(s*dot(a,z),t*b0) for z in H] for a in gram(B,D)]
 assert K[4]==list(map(F,[0,0,0,0,1,0,0,0,0]))
 assert all(K[i][g]==0 for i in (0,1,2) for g in (4,5))
 return K,P,b0

def run():
 I=get('input');K,P,H=model(I)
 M=I['limits'];Wt=I['weights'];n=I['N']
 U=F(M['control']);theta=F(M['actuation']);E=F(M['head'])
 z=lift(list(map(F,I['X0'])),*map(F,I['encoder']));e=F(I['epsilon']);ref=list(map(F,I['target']))
 q1,q2,xi,R=map(F,[Wt['gap'],Wt['speed'],Wt['decay'],Wt['control']])
 sigma=F(I['sigma'][3]);dt=F(1,30)
 # Active-set step on controlled vehicle, followed by 1-d envelope on its first input.
 rows=[]
 for i in range(1,n+1):
  rows.append((q1,z[0]-ref[0]+i*dt*(e-z[1]),E*dt*i+theta*dt*dt*i*(i-1)/2,[-dt*dt*max(i-1-j,0) for j in range(n)]))
  rows.append((q2,z[1]-ref[1],theta*dt*i,[dt*int(j<i) for j in range(n)]))
 last=(z[2]+dt*(z[1]-z[3])-ref[2])**2*q1*xi
 def envelope(A,b,c):
  # For a first-step HDV velocity, minimization over E and injected disturbances is at box vertices.
  ans=None;count=0
  for d,f in itertools.product([e-E,e+E],[-theta,theta]):
   base=z+[F(0),d,f];L=dot(K[3],base)-sigma-ref[3];s=K[3][6]
   x,D0=affmul(P,base);B=[a[6]*D0 for a in P];z0=sigma/(D0*H)
   v=sum(abs(2*a-bb*5) for a,bb in zip(x,B));m=sum(bb if 2*a>=5*bb else -bb for a,bb in zip(x,B))
   k=(v+5*m)//2
   keys=collections.Counter()
   for a,bb in zip(x,B):
    if bb and -U < -F(a,bb)< U:keys[-F(a,bb)]+=2*abs(bb)
   lo=-U
   for hi in sorted(keys)+[U]:
    count+=1;l=L-z0*k;t=s-z0*m
    if min(l+t*lo,l+t*hi)<=0:raise ValueError("requires upper branch")
    u=max(lo,min(hi,-(b+xi*q2*l*t)/(A+xi*q2*t*t)))
    loss=A*u*u+2*b*u+c+xi*q2*(l+t*u)**2
    if ans==None or loss<ans[0]:ans=loss,u,d,f,l+t*u
    m+=keys[hi];k-=int(keys[hi]*hi);lo=hi
  return ans,count
 guess=[F(0)]*n
 for it in range(20):
  Q=[[R*int(j==i) for j in range(n)] for i in range(n)];g=[F(0)]*n;c=last
  def activity(vec):
   return [int(b+dot(d,vec)>r)-int(b+dot(d,vec)<-r) for _,b,r,d in rows]
  sig=activity(guess)
  for (w,b,r,d),flag in zip(rows,sig):
   if flag==0:continue
   v=b-r*flag;c+=w*v*v
   for j in range(n):
    g[j]+=w*d[j]*v
    for l in range(n):Q[j][l]+=w*d[j]*d[l]
  inv22=inv([t[1:] for t in Q[1:]])
  B=[-dot(t,g[1:]) for t in inv22];F0=[-dot(t,Q[0][1:]) for t in inv22]
  A=Q[0][0]+dot(Q[0][1:],F0);b=g[0]+dot(Q[0][1:],B);c+=dot(g[1:],B)
  (cost,u0,d0,f0,dist),num=envelope(A,b,c)
  guess=[u0]+[z1+u0*z2 for z1,z2 in zip(B,F0)]
  if sig==activity(guess):break
 else:raise ValueError('inspect active set')
 assert max(map(abs,guess))<=U
 no_follower=-b/A;trajectory=[]
 for i in range(n):
  y=[]
  for m,(w,b,r,a) in enumerate(rows[2*i:2*i+2]):
   t=b+dot(a,guess);y.append(ref[m]+max(t-r,0)+min(t+r,0))
  y+=([z[2]+dt*(z[1]-z[3]),ref[3]+dist] if not i else ref[2:])
  trajectory.append(list(map(str,y)))
 save('solution',dict(input_sha256=h('input.json'),u=list(map(str,guess)),x=trajectory,objective=str(cost),first_corner=list(map(str,[d0,f0])),pieces=num,output='candidate pending full set enclosure and lower-bound certification'))
 save('report',dict(status='candidate_pending_proof',credit=False,input_sha256=h('input.json'),solution_sha256=h('solution.json'),u=list(map(float,guess)),value=float(cost),first_response= float(dist),controlled_only_stationary_action=float(no_follower),piece_count=num))
run()
