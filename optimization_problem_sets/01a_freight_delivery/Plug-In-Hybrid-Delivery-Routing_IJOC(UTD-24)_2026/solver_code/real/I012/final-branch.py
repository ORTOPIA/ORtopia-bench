"""Exact integer lower bounds from independently checkable route-partition LP duals."""
import heapq, json, math, sys, time
from pathlib import Path
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'shared-tools'/'highs-cp312'))
import numpy as np
import highspy as hs
def read(name):return json.loads((root/name).read_bytes())
def save(name,value):
    tmp=(root/name).with_suffix('.pending')
    tmp.write_text(json.dumps(value,sort_keys=True,separators=(',',':'))+'\n');tmp.replace(root/name)
j=read('instance.json');n=j['N'];K=j['K'];certificate=read('cuts-0.json')
warm=read('enum-candidate.json')
runs=[]
if (root/'wide-run.json').exists():
    run=read('wide-run.json');assert run['complete_enumeration']
    slack=run['slack'];routefile='wide-routes.txt'
else:
    completed_runs=[row for row in runs if row['complete_enumeration']]
    slack=completed_runs[-1]['slack'];routefile=f'complete-{slack}.txt'
A={(v['i'],v['j']%(n+1)):v for v in j['edges']}
def price(rr):return sum(A[u,v]['energy_j'] for u,v in zip((0,)+rr,rr+(0,)))
best={}
def admit(rr):
    rr=tuple(rr);mask=sum(1<<(i-1) for i in rr);cand=(price(rr),rr)
    if mask not in best or cand<best[mask]:best[mask]=cand
for rr in warm['routes']:admit(rr)
with (root/routefile).open() as f:
    for line in f:
        length,*rr=map(int,line.split());assert length==len(set(rr))==len(rr)
        admit(rr)
masks=sorted(best);columns=[best[m] for m in masks]
save('final-universe.json',dict(threshold=slack,mask_cost=[[m,best[m][0]] for m in masks]))
S=1000
cc=np.array([b[0]*S for b in columns],dtype='int64')
tri=[tuple(t) for t in certificate['triples']]
D=np.zeros((len(columns),n+1+len(tri)),dtype=np.int64)
for v,(cost,rr) in enumerate(columns):
    ids=set(rr)
    for i in rr:D[v,i-1]=1
    D[v,n]=1
    for i,g in enumerate(tri):
        D[v,n+i+1]=len(ids.intersection(g))>=2
lp=hs.Highs()
for k,v in [('output_flag',False),('threads',1),('parallel','off'),('solver','simplex'),('time_limit',12.),('dual_feasibility_tolerance',1e-8),('primal_feasibility_tolerance',1e-8)]:
    lp.setOptionValue(k,v)
for _ in range(n):lp.addRow(1.,1.,0,[],[])
lp.addRow(-hs.kHighsInf,K,0,[],[])
for g in tri:lp.addRow(-hs.kHighsInf,1.,0,[],[])
for i,row in enumerate(D):
    ix=np.flatnonzero(row)
    lp.addCol(cc[i]/(1e6*S),0.,hs.kHighsInf,len(ix),ix,np.ones(len(ix)))
for i in range(n):
    lp.addCol(1e5,0.,hs.kHighsInf,1,[i],[1.])
idx=np.arange(len(columns),dtype=np.int32);prev=np.ones(len(columns),dtype=bool)
nodes=[{}];lbroot=certificate['unrounded_bound_j']
queue=[(lbroot,0,0,())]; incumbent=warm['objective'];save('final-candidate.json',warm)
start=time.monotonic(); solved=0
excluded_lower=32*((lbroot+slack+32)//32)
while queue and queue[0][0]<excluded_lower and time.monotonic()-start<75:
    inherited,depth,node,branches=heapq.heappop(queue)
    if inherited>=incumbent:continue
    ok=np.ones(len(columns),dtype=bool)
    for i,k,joined in branches:
        l=D[:,i-1];r=D[:,k-1]
        ok &= l==r if joined else (l+r<=1)
    changes=np.flatnonzero(prev!=ok).astype(np.int32)
    if len(changes):lp.changeColsBounds(len(changes),changes,np.zeros(len(changes)),np.where(ok[changes],hs.kHighsInf,0.))
    prev=ok
    support=idx[ok]
    if not len(support) or not np.all(D[ok,:n].any(axis=0)):
        nodes[node]={'empty_customer':True};continue
    lp.run();sol=lp.getSolution()
    if not sol.dual_valid:break
    prices=np.rint(np.asarray(sol.row_dual)*1e6*S).astype(np.int64)
    prices[n:]=np.minimum(prices[n:],0)
    residual=int(np.min((cc-D@prices)[ok]))
    total=int(np.sum(prices[:n]))+K*int(prices[n])+int(np.sum(prices[n+1:]))+K*min(0,residual)
    lower=max(inherited,32*((total+32*S-1)//(32*S)))
    nodes[node]={'prices':prices.tolist()}
    if lower>=incumbent:continue
    values=np.asarray(sol.col_value[:len(columns)])
    used=[columns[i][1] for i in np.flatnonzero(values>1.-1.e-7)]
    if len(used)<=K and sorted(i for rr in used for i in rr)==list(range(1,n+1)):
        energy=sum(map(price,used))
        if energy<incumbent:
            incumbent=energy;save('final-candidate.json',dict(routes=used,objective=energy,service_seconds=0))
            print('incumbent',incumbent,flush=True)
    if lower>=incumbent:continue
    active=np.flatnonzero(values>1.e-8)
    membership=D[active,:n]
    shares=(membership.T*values[active])@membership
    ranked=sorted(((abs(shares[i,k]-.5),i+1,k+1) for i in range(n) for k in range(i+1,n) if 1e-7<shares[i,k]<1.-1e-7))
    if not ranked:
        # Precise fallback when fractional coefficients are below tolerance.
        ranked=[(1,i,k) for i in range(1,n+1) for k in range(i+1,n+1)
                if np.any(ok & (D[:,i-1]+D[:,k-1]==2)) and np.any(ok & (D[:,i-1]+D[:,k-1]==1))]
    if not ranked:break
    _,i,k=ranked[0]
    left=len(nodes);nodes.extend([{},{}]); nodes[node].update(pair=[i,k],children=[left,left+1])
    for joined in (0,1):heapq.heappush(queue,(lower,depth+1,left+joined,branches+((i,k,joined),)))
    solved+=1
    if solved%25==0: print('split',solved,'open',len(queue),'front',queue[0][0],'upper',incumbent,flush=True)
save('final-tree.json',dict(scale=S,triples=tri,nodes=nodes,complete=not queue,energy_grid=32))
print('finished',len(nodes),incumbent,time.monotonic()-start,flush=True)
