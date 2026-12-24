"""Independent Bellman witness replay, using the undiscounted source kernels and exact integer numerators."""
from fractions import Fraction
import numpy as np


def replay(d,a,grid,scale,V,actions=None):
    s=d['levels'];n=s*s;upper=actions is not None;g=grid
    if g%4 or not 4<=g<=128 or not 1<=scale<=4096:raise ValueError('Invalid grid')
    expected=(n,g+1,2) if upper else (n,g+1)
    if V.dtype.kind not in 'iu' or V.shape!=expected or V.min()<0 or V.max()>18*1024*scale:raise ValueError('Invalid value function')
    if upper and (actions.shape!=expected[:2] or actions.dtype.kind not in 'iu' or np.any(actions>1)):raise ValueError('Invalid policy')
    for first in range(0,n,8192):
        ids=np.arange(first,min(n,first+8192));r,c=np.divmod(ids,s)
        for act in range(2):
            H=a['transition_numerators'][act];Dobs=int(a['signal_denominators'][act])
            T=int(H[0].sum());D=T*Dobs;C=a['cost_coefficients'][act]
            active=[coef[0]+coef[1]*a['backlog'][r]+coef[2]*a['congestion'][c] for coef in C]
            nextm=[np.minimum(s-1,np.maximum(0,r+dr))*s+np.minimum(s-1,np.maximum(0,c+dc)) for dr,dc in a['public_moves'][act]]
            for j in range(g+1):
                if upper:
                    use=actions[ids,j]==act
                    if not np.any(use):continue
                    dst=[i[use] for i in nextm];local=ids[use]
                    rhs=[2*D*scale*(2*v[use].astype('i8')+int(close)) for v,close in zip(active,a['closing_cost'])]
                else:
                    rhs=2*D*scale*((g-j)*(2*active[0].astype('i8')+int(a['closing_cost'][0]))+j*(2*active[1].astype('i8')+int(a['closing_cost'][1])))
                for y in (0,1):
                    E=a['signal_one_numerators'][act] if y else Dobs-a['signal_one_numerators'][act]
                    joint=[int(((g-j)*H[0,h]+j*H[1,h])*E[h]) for h in (0,1)]
                    mass=sum(joint);z=g*joint[1];q,rem=divmod(z,mass)
                    if upper:
                        mem=q+int(2*rem>=mass)
                        for v in dst:
                            for h in (0,1):
                                rhs[h]+=int(H[h,0]*E[0])*V[v,mem,0].astype('i8')+int(H[h,1]*E[1])*V[v,mem,1].astype('i8')
                    else:
                        nxt=min(g,q+1)
                        for v in nextm:rhs+=(mass-rem)*V[v,q].astype('i8')+rem*V[v,nxt].astype('i8')
                if upper:
                    if any(np.any(4*D*V[local,j,h].astype('i8')<rhs[h]) for h in (0,1)):raise ValueError('Implementable infinite policy is not a supersolution')
                elif np.any(4*D*g*V[ids,j].astype('i8')>rhs):raise ValueError('Revealed-information grid is not a subsolution')
    i=g//4;j=3*i
    if not upper:return Fraction(int(V[:,i].sum(dtype='i8'))+int(V[:,j].sum(dtype='i8')),2*n*scale*1024)
    n0=3*int(V[:,i,0].sum(dtype='i8'))+int(V[:,i,1].sum(dtype='i8'))
    n1=int(V[:,j,0].sum(dtype='i8'))+3*int(V[:,j,1].sum(dtype='i8'))
    return Fraction(n0+n1,8*n*scale*1024)
