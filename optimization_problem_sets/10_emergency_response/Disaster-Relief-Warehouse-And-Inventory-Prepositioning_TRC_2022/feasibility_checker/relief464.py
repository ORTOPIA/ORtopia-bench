"""P0464 registered large-instance feasibility checks."""

import numpy as np

def endpoint_indices(d):
    n,t,e=d['sites'],d['items'],d['roads']
    base=n;block=np.arange(n*t,dtype='int32').reshape(n,t)
    demand=base+block;purchase=base+n*t+block;survival=base+2*n*t+np.arange(n,dtype='int32')
    road=base+2*n*t+n+np.arange(e,dtype='int32')
    return demand,purchase,survival,road

def catalog(d,a):
    n,t,e=d['sites'],d['items'],d['roads'];src,dst=a['road'].T;k=len(a['mean'])
    D,P,R,V=endpoint_indices(d);pieces=[]
    for mask in range(1<<n):
        q=(mask>>np.arange(n))&1
        hit=q.astype(bool);down=hit[src]|hit[dst]
        active=np.r_[D[hit].ravel(),P[hit].ravel(),R[hit],V[down]]
        num=1<<len(active);rows=np.arange(num,dtype='int32')[:,None]
        z=np.full((num,k),-1,dtype='int8')
        z[:,:n]=q;z[:,active]=(rows>>np.arange(len(active)))&1
        pieces.append(z)
    return np.concatenate(pieces)

def physical(d,a,Z):
    n=d['sites'];q=Z[:,:n].astype(bool);D,P,R,V=endpoint_indices(d);src,dst=a['road'].T
    def at(index,low,high):return low+(high-low)*np.maximum(0,Z[:,index])
    demand=q[:,:,None]*at(D,a['demand_lo'],a['demand_hi'])
    purchase=q[:,:,None]*at(P,a['procure_lo'],a['procure_hi'])
    survival=np.where(q,at(R,a['rho_lo'],a['rho_hi']),1)
    limit=np.where(q[:,src]|q[:,dst],at(V,a['road_lo'],a['road_hi']),a['nominal'])
    return demand,purchase,survival,limit

def verify(d,a,s):
    bad=dict(passed=False);Z=catalog(d,a);n,t,e=d['sites'],d['items'],d['roads'];S=len(Z);k=len(a['mean']);tol=3e-5
    shapes=dict(opening=(n,),stock=(n,t),delta=(1,),moment_price=(k,),inactive_price=(k-n,),flow=(S,e,t),local_cost=(S,n,t))
    if any(name not in s or s[name].shape!=shape or not np.isfinite(s[name]).all() for name,shape in shapes.items()):return bad
    op,stock,delta,lam,neg,flow,cost=(np.asarray(s[name]) for name in shapes)
    if np.any(np.abs(op-np.rint(op))>1e-5) or np.any((op< -tol)|(op>1+tol)) or np.any(stock< -tol) or np.any(stock@a['volume']>a['space']*op+tol):return bad
    if np.any(neg>np.minimum(0,lam[n:])+tol) or np.any(flow< -tol):return bad
    demand,purchase,survival,road=physical(d,a,Z)
    if np.any(flow@a['handling']>road+tol):return bad
    balance=demand-stock[None,:,:]*survival[:,:,None]
    for edge,(i,j) in enumerate(a['road']):
        balance[:,i]+=flow[:,edge];balance[:,j]-=flow[:,edge]
    procure=np.minimum(np.maximum(balance,0),purchase);short=np.maximum(balance-procure,0);excess=np.maximum(-balance,0)
    physical_cost=procure*a['buy']+short*a['unmet']+excess*a['hold']
    if np.any(cost+tol<physical_cost):return bad
    budget=delta[0]+(Z==1)@lam+(Z[:,n:]<0)@neg
    used=cost.sum(axis=(1,2))+(flow*a['trans']).sum(axis=(1,2))
    if np.any(budget+tol<used):return bad
    objective=a['opening']@op+(stock*a['acquire']).sum()+a['mean']@lam+delta[0]
    return dict(passed=True,objective=float(objective),verified_damage_states=len(Z),covered_joint_vertices=1<<k,open_warehouses=int(np.rint(op).sum()))
