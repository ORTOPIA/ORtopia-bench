from path433 import *
from scipy.optimize import milp,Bounds,LinearConstraint
import warnings
warnings.filterwarnings("ignore",message="Unrecognized options")
from scipy.sparse import csc_matrix
validrows=np.arange(60)[None,:]<size[:,None]
off=np.r_[0,np.cumsum(size,dtype=np.int32)]
C=csc_matrix((np.ones(off[-1],np.int16),seq[validrows],off),shape=(n,m))
R=C.tocsr()
savebest=10**13
def candidate(orders):
    ix=np.unique(np.concatenate(orders))
    return ix[valid[ix]]
def patch(active,base,limit=1.,seed=1300,verbose=False):
    used=seq[active];used=used[used>=0]
    mask=np.zeros(n,np.int16);mask[used]=1
    if base is None:
        eligible=np.flatnonzero((C.T@mask==size)&valid).astype(np.int32)
    else:
        eligible=base[((C[:,base].T@mask)==size[base])&valid[base]]
    incumbent=cost[active].sum()
    if len(eligible)<=len(used)*1.2:return active
    block=C[:,eligible][used,:].tocsr()
    tic=time.time();z=milp(cost[eligible],integrality=np.ones(len(eligible),np.uint8),bounds=Bounds(0,1),constraints=LinearConstraint(block,1.,1.),options={'threads':1,'time_limit':limit,'mip_rel_gap':0.})
    if verbose:print('patch',len(active),len(used),len(eligible),round(time.time()-tic,3),z.status,int(incumbent),z.mip_dual_bound,z.fun,flush=True)
    if z.x is not None and z.fun<incumbent-.5:return eligible[z.x>.5]
    return active
if __name__=='__main__':
    z=np.load('path433.npz');s=z['s7']
    for i in range(0,300,25):
        y=patch(s[i:i+5],None,.25,verbose=True)
