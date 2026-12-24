from dual import *
import io,base64,subprocess
s0=dict(np.load(r/'starts/P0202-large.npz',allow_pickle=False))
assert np.array_equal(s0['ship'],np.tile(np.arange(N),W+1))
assert np.array_equal(s0['step'],np.repeat(np.arange(W+1),N))
I=np.arange(N)
durs=a['h']
sm=np.ascontiguousarray((s0['time']-1)*2+s0['profile']).reshape(W+1,N)
berths=s0['berth'].argmax(1)
diff=a['upper']-a['lower']
rel=np.vstack((a['af'],a['release']))-1
options=np.arange(2*T)
end=options[None,:]//2+durs[:,options%2]-1
pen0=a['plan'][:,None]*(np.maximum(0,a['ae'][:,None]-1-options//2)+np.maximum(0,end+1-a['be'][:,None]))
def parts(sol):
 f=sol//2+durs[I,sol%2]-1
 moves=pen0[I,sol[0]].sum()
 late=np.sum(np.maximum(f[1:]-f[0],0)*a['delay'],axis=1)
 return moves,late
def total(sol):
 x,y=parts(sol);return x+a['prob']@y
def make(sol,bb=berths,yard=None):
 v={k:z.copy()for k,z in s0.items()}
 if yard is not None:
  v['yard']=yard.astype(float)
  v['indicator']=(a['load']>=10*yard).astype(float)
  v['tau']=v['indicator']*v['yard']
  v['share']=np.maximum(0,a['load']-10*yard)/10.
 v['profile']=(sol%2).ravel().astype(np.int64);v['time']=(sol//2+1).ravel().astype(np.int64)
 v['berth']=np.eye(12)[bb]
 ends=sol//2+durs[I,sol%2]
 v['early']=np.maximum(0,a['ae']-sol[0]//2-1).astype(float)
 v['late']=np.maximum(0,ends[0]-a['be']).astype(float)
 v['delay']=np.maximum(ends[1:]-ends[0],0).astype(float)
 return v
def check(sol,name,bb=berths,yard=None):
 v=make(sol,bb,yard)
 buf=io.BytesIO();np.savez_compressed(buf,**v)
 file=b/(name+'.json')
 file.write_text(json.dumps(dict(npz_base64=base64.b64encode(buf.getvalue()).decode())))
 ck=r.parent.parent/'base/P0202/solver_code/check_feasibility.py'
 z=subprocess.run([sys.executable,'-B',str(ck),'--strict','--scale','large','--instance',str(sd/'instance.json'),'--solution',str(file)],capture_output=True)
 print('check',z.returncode,z.stdout[:360],z.stderr[-280:],flush=True)
 assert z.returncode==0
 rep=json.loads(z.stdout);assert rep['strict']and rep['passed']
 (b/(name+'.strict')).write_bytes(z.stdout)
 return rep['objective']
def estimate(sol):
 X=np.load(b/'priced.npz')['X'];g0=np.zeros_like(end,dtype=np.float64)
 rec=np.zeros((W,N))
 f0=end[I,sol[0]]
 charges=np.minimum(pricecap[:,0],1.e6) # unused
 capcharge=(X*pricecap).sum(axis=(1,2))
 for i in range(N):
  M=np.full((W+1,T),1.e8)
  for k in range(2):
   du=int(durs[i,k]);ge=np.zeros((W+1,T))
   for j in range(du):
    dt=du-1-j;u=work[i,k,j]
    ge[:,dt:]+=X[:,:T-dt,0]*u+X[:,:T-dt,1]*(u//2)
   ge[np.arange(T)<rel[:,i:i+1]+du-1]=1.e8
   M=np.minimum(M,ge)
  future=M[1:];dlay=np.arange(T)*a['delay'][i]
  left=np.minimum.accumulate(future,axis=1)
  right=np.minimum.accumulate((future+dlay)[:,::-1],axis=1)[:,::-1]-dlay
  K=np.minimum(left,right)
  g0[i]=np.r_[a['prob']@K,np.full(3,1.e8)][end[i]]
  rec[:,i]=K[:,f0[i]]
 return g0+pen0,rec.sum(1)-capcharge[1:]
if __name__=='__main__':
 x,y=parts(sm);q,p=estimate(sm)
 print(x,y@a['prob'],p@a['prob'],(y-p)@a['prob'])
 print(np.quantile(y-p,[0,.25,.5,.75,1]));print('plan-slack',x+p@a['prob']-np.load(b/'priced.npz')['dual'])
 check(sm,'initial')
