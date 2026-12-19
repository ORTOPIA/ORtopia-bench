"""P0459 registered large-instance feasibility checks."""

from itertools import permutations
import numpy as np

def layers(d,a):
    xy=np.asarray(a["xy"],dtype=np.int16);J,K=d["first"],d["second"];T=d["horizon"]
    # Only the coordinates of actual support addresses enter this metric.
    D=np.abs(xy[:,0,None]-xy[None,:,0])+np.abs(xy[:,1,None]-xy[None,:,1])
    base=d["early_distance"]
    prefix=[];lookup={};parent=[];target=[];reward=[]
    for i in (1,2):
        for z in range(J):
            first=3+z
            for accept in (0,1):
                due={1,2}|({first} if accept else set())
                for dest in sorted(due):
                    waiting=dest==i
                    time=base+(d["wait"] if waiting else int(D[i,dest]))
                    left=tuple(sorted(due if waiting else due-{i}))
                    state=(dest,time,left)
                    # Departing from the current vertex performs its service.
                    visit=tuple(node for node in left if node!=dest)
                    route=min(sum(int(D[b,c]) for b,c in zip((dest,)+p,p+(0,))) for p in permutations(visit))
                    if time+route>T:continue
                    if state not in lookup:
                        lookup[state]=len(prefix);prefix.append(state)
                    target.append(lookup[state]);reward.append(accept);parent.append((i-1)*J+z)
    # Upon the second reveal no further calls occur. Enumerating route
    # permutations tests feasibility of each of the four admissions; additional
    # waits cannot reduce travel or earn a reward.
    b0=3+J+np.arange(0,2*K,2);b1=b0+1
    masks=np.ones((len(prefix),K,4),dtype=bool)
    for row,(loc,time,left) in enumerate(prefix):
        visits=tuple(p for p in left if p!=loc)
        for choice,add in ((1,(-1,)),(2,(-2,)),(3,(-1,-2))):
            best=np.full(K,np.iinfo(np.int16).max,dtype=np.int16)
            for perm in permutations(visits+add):
                path=(loc,)+perm+(0,);dist=0
                for v,w in zip(path,path[1:]):
                    v=b0 if v==-1 else b1 if v==-2 else v
                    w=b0 if w==-1 else b1 if w==-2 else w
                    dist=dist+D[v,w]
                best=np.minimum(best,dist)
            masks[row,:,choice]=time+best<=T
    return np.array(parent,dtype=np.int32),np.array(target,dtype=np.int32),np.array(reward,dtype=np.int8),prefix,masks

def decisions(d,a):
    parent,target,gain,prefix,mask=layers(d,a)
    leaf,action=np.nonzero(mask.reshape(-1,4))
    leaf=leaf.astype(np.int32);action=action.astype(np.int8)
    return parent,target,gain,len(prefix),leaf,action

def verify(d,a,sol):
    parent,target,gain,H,leaf,action=decisions(d,a);J,K=d["first"],d["second"]
    r,m,h,y=(np.asarray(sol[z]) for z in ("root","middle","post","late"))
    if any(v.shape!=sh or not np.isfinite(v).all() for v,sh in ((r,(2,)),(m,parent.shape),(h,(H,)),(y,leaf.shape))):
        return dict(passed=False,objective=0.)
    wa=a["first_weight"];wb=a["second_weight"];fp=wa/wa.sum();sp=wb/wb.sum()
    err=max(abs(r.sum()-1),*(max(0.,-float(v.min()),float(v.max())-1) for v in (r,m,h,y)))
    err=max(err,np.max(abs(np.bincount(parent,weights=m,minlength=2*J)-np.repeat(r,J))))
    err=max(err,np.max(abs(h-np.bincount(target,weights=m*fp[parent%J],minlength=H))))
    err=max(err,np.max(abs(np.bincount(leaf,weights=y,minlength=H*K)-np.repeat(h,K))))
    prizes=np.array([0,1,1,2],dtype=np.int8)[action]
    value=float(np.dot(m,gain*fp[parent%J])+np.dot(y,prizes*sp[leaf%K]))
    terminal=np.zeros(H*K,dtype=np.int8)
    np.maximum.at(terminal,leaf,prizes)
    future=terminal.reshape(H,K).astype(np.int64)@wb
    decision=wb.sum()*gain.astype(np.int64)+future[target]
    first=np.zeros(2*J,dtype=np.int64)
    np.maximum.at(first,parent,decision)
    root=first.reshape(2,J)@wa
    return dict(passed=bool(err<=1.e-6),objective=value,maximum_violation=float(err),
                expanded_reachable_observations=H*K,feasible_final_actions=len(leaf),
                global_optimum_numerator=int(root.max()),global_optimum_denominator=int(wa.sum()*wb.sum()),
                root_action_numerators=root.tolist(),proof_method="Integer Bellman induction over every feasible admission and destination after each release, with exhaustive tour feasibility.")
