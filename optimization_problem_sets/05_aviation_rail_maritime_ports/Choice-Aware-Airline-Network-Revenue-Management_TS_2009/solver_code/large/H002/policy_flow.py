from itertools import product
import numpy as np

def graph(a):
    c=a['capacity'];A=a['incidence']
    states=np.array(list(product(*(range(i+1) for i in c))),dtype='i4')
    owner,ticket=np.nonzero(np.all(states[:,None,:]>=A[None,:,:],axis=2))
    child=np.ravel_multi_index((states[owner]-A[ticket]).T,c+1)
    first=np.searchsorted(owner,np.arange(len(states)+1))
    depth=np.full(len(states),np.iinfo('i4').max,dtype='i4');depth[-1]=0
    # A purchased ticket strictly reduces the mixed-radix inventory index.
    for s in range(len(states)-1,-1,-1):
        if depth[s]<len(states):
            np.minimum.at(depth,child[first[s]:first[s+1]],depth[s]+1)
    return states,owner,ticket,child,depth

