"""P0540 registered large-instance feasibility checks."""

import numpy as np

def outcomes(a,g):
    result=[]
    for act in range(2):
        trans=a['transition_numerators'][act];sensor=a['signal_one_numerators'][act];den=int(a['signal_denominators'][act]);D=int(sum(trans[0]))*den
        lens=[]
        for y in range(2):
            emission=sensor if y else den-sensor
            M=trans*emission
            j=np.arange(g+1);u=(g-j)*M[0,0]+j*M[1,0];v=(g-j)*M[0,1]+j*M[1,1];mass=u+v
            left=g*v//mass;right=np.minimum(g,left+1);rightweight=g*v-left*mass;near=left+(2*rightweight>=mass)
            lens.append((left,right,mass-rightweight,rightweight,near,M))
        result.append((D,lens))
    return result

def geometry(d,a,ids):
    s=d['levels'];row,col=np.divmod(ids,s);locations=[];cost=[]
    for mov,coef in zip(a['public_moves'],a['cost_coefficients']):
        locations.append([np.clip(row+x,0,s-1)*s+np.clip(col+y,0,s-1) for x,y in mov])
        cost.append([int(base)+int(b)*a['backlog'][row].astype('i8')+int(c)*a['congestion'][col].astype('i8') for base,b,c in coef])
    return locations,cost

def upper_backup(a,g,scale,U,policy,geom,kern):
    loc,cost=geom;out=None
    for act in range(2):
        D,channels=kern[act]
        total=np.zeros((*policy.shape,2),'i8')
        for h in range(2):total[:,:,h]=2*D*scale*(2*cost[act][h][:,None]+int(a['closing_cost'][h]))
        for idx in loc[act]:
            part=U[idx].astype('i8')
            for left,right,lw,rw,near,M in channels:
                # Each surviving observation updates the finite controller using
                # only its current memory, selected action and new public signal.
                nxt=part[:,near]
                for h in range(2):total[:,:,h]+=M[h,0]*nxt[:,:,0]+M[h,1]*nxt[:,:,1]
        q=(total+4*D-1)//(4*D)
        if out is None:out=q
        else:np.copyto(out,q,where=policy[:,:,None].astype(bool))
    return out
