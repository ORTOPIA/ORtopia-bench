from util import *
pid='P0012';d,a=load(pid)
D=a['duration'];R=d['rooms'];t=np.load("schedule12.npy");T=d['regular']
assert t.dtype.kind in 'iu' and np.min(t)>=0 and D.min()>0 and D.max()<=T
s={}
cost=F(0)
for j,n in enumerate(R):
 start=t+j*D[:,0]
 release=int(sum(sorted(D[:,0])[:n]))if j else 0
 total=max(0,int(D[:,j].sum())+release-T*n)
 room=np.zeros(len(D),dtype=int);last=np.zeros(n,dtype=int)
 for i in np.argsort(start):
  free=np.flatnonzero(last<=start[i]);r=free[np.argmax(last[free])]
  room[i]=r;last[r]=start[i]+D[i,j]
 overtime=np.maximum(0,last-T);assert overtime.sum()==total
 cost+=F(a['fixed'][j])*n+F(a['overtime'][j])*total
 for k,v in zip(('room','start','overtime'),(room,start,overtime)):s[k+str(j)]=v
save(pid,d,a,s,dict(exact=True,lower=float(cost),upper=float(cost),objective_exact=str(cost),overtime=[int(s['overtime'+str(j)].sum()) for j in range(2)],schedule_hash=sha(Path('schedule12.npy').read_bytes())))
