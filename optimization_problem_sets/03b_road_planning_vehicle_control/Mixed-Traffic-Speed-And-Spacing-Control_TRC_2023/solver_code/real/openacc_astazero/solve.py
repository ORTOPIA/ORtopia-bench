"""Solve the native box-constrained quadratic exactly in its measured Hankel row span."""
from fractions import Fraction
from pathlib import Path
import csv
import json
import math
import numpy as np
from flint import fmpz_mat

D = Path(__file__).resolve().parent

def system():
    inp=json.loads((D/'instance.json').read_text())
    a=np.loadtxt(D/'observations.csv',dtype=np.int64,skiprows=1,delimiter=',')
    t,p,n=inp['train_samples'],inp['past'],inp['horizon']
    assert len(a)==t+p+inp['holdout_samples']
    speed=a[:,2:7]-inp['speed_reference_milli']
    gap=a[:,7:11]-inp['spacing_reference_milli']
    acc=a[:,11:15]
    keys=[]; target=[]; slots=[[] for _ in range(4)]; bounds={}
    def add(label,rhs,components,box=None):
        j=len(keys)
        keys.append(label);target.append(int(rhs))
        for car,arr,lag,sgn in components:
            slots[car].append((j,sgn*arr[lag:lag+t-p-n+1]))
        if box is not None:bounds[j]=box
    for i in range(4):
        for name,arr,span,start in [('vf',speed[:,i+1],n,p),('sf',gap[:,i],n,p),('uf',acc[:,i],n,p),('vp',speed[:,i+1],p,0),('sp',gap[:,i],p,0)]:
            for h in range(span):
                box=None
                if name=='sf':box=[v-inp['spacing_reference_milli'] for v in inp['spacing_box_milli']]
                if name=='uf':box=inp['accel_box_milli']
                add([name,i,h],arr[t+h] if name in ('vp','sp') else 0,[(i,arr,start+h,1)],box)
    no=len(keys)
    for i in range(4):
        for name,arr in [('up',acc[:,i]),('ep',speed[:,i])]:
            for h in range(p):add([name,i,h],arr[t+h],[(i,arr,h,1)])
        for h in range(n):
            items=[(i,speed[:,i],p+h,1)]
            if i:items.append((i-1,speed[:,i],p+h,-1))
            add(['ef' if i==0 else 'couple',i,h],0,items)
    G=np.zeros((len(keys),len(keys)),dtype=np.int64); ranks=[]
    for slot in slots:
        ids,rows=zip(*slot); mat=np.stack(rows)
        # Integral BLAS result is exact when all intermediate sums of absolute products fit 53 bits.
        assert int(abs(mat).max())**2*mat.shape[1] < 2**53
        f=mat.astype(float);block=np.rint(f@f.T).astype(np.int64)
        G[np.ix_(ids,ids)]+=block
        # Independent certificate recomputes this dimension without the shared/duplicate rows.
        ranks.append(int(fmpz_mat(block.tolist()).rank()))
    return inp,keys,np.array(target,dtype=np.int64),no,bounds,G,ranks

def solve():
    j,keys,v,no,bounds,G,ranks=system(); lam=j['scale']**2
    active=[]
    for it in range(250):
        ix=list(range(len(keys)))+[k for k,b in active]
        rhs=np.concatenate((v,[b for k,b in active])).astype(np.int64)
        K=G[np.ix_(ix,ix)].copy()
        K[np.arange(no),np.arange(no)]+=lam
        c=np.linalg.solve(K.astype(float),rhs.astype(float)*lam)
        s=G[:,ix].astype(float)@c/lam
        outside=[(max(lo-s[k],s[k]-hi),k,lo if s[k]<lo else hi) for k,(lo,hi) in bounds.items() if k not in {k for k,b in active}]
        worst=max(outside,default=(0,None,None))
        if worst[0]>1e-5:
            active.append((worst[1],worst[2]));continue
        invalid=[(abs(c[len(keys)+a]),a) for a,(k,b) in enumerate(active)
                 if (c[len(keys)+a] < -1e-7 if bounds[k][0]==b else c[len(keys)+a] > 1e-7)]
        if invalid:
            active.pop(max(invalid)[1]);continue
        break
    else:raise RuntimeError('active set did not converge')
    exact=fmpz_mat(K.tolist()).solve(fmpz_mat([[int(x)*lam] for x in rhs]))
    # Storing multipliers is enough to recover every g, z, spacing and acceleration uniquely.
    cs=[Fraction(str(val)) for val in exact.entries()]
    den=math.lcm(*(q.denominator for q in cs))
    nums=[q.numerator*(den//q.denominator) for q in cs]
    ans=dict(row_order=keys,objective_rows=no,denominator=str(den),numerators=list(map(str,nums)),
             active=[[keys[k],int(b)] for k,b in active],per_subsystem_feature_ranks=ranks,
             multiplier_convention='g = sum(Brow * coefficient) / scale^2; coefficient=numerator/denominator. Feature rows are in milli-units.')
    (D/'solution.json').write_text(json.dumps(ans,separators=(',',':'))+'\n')
    print('exact',len(keys),len(active),sum(ranks),len(str(den)),flush=True)
if __name__=='__main__':
    solve()
