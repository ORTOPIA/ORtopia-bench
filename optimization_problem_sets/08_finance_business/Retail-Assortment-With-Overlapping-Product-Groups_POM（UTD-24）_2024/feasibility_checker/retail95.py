"""P0095 registered large-instance feasibility checks."""

import numpy as np
import ranked_assortment as retail

def verify(d,a,s):
    x=np.unpackbits(s['selected'],count=len(a['items'])).astype(bool);z=s['z'];y=s['y'];p=a['pairs'];tot=a['items'][x].sum(axis=0)
    obj=(tot[0]+np.sum(a['returns']*z*tot[4:,None]))/(1+np.sum(a['den']*z))
    plan=retail.encoded_plan(x,z,y); replay=retail.check_overlap(d['assortment'],{'objective':float(obj),'retail_plan':plan})
    return dict(passed=bool(replay['passed'] and not np.any(x[p[:,0]]&x[p[:,1]])),objective=float(obj))
