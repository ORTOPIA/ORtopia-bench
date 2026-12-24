"""Infinite-total-cost mixed-observability control and certified grid/finite-memory bounds."""
from fractions import Fraction as F
import hashlib,io,json
from pathlib import Path
from zipfile import ZipFile,ZipInfo
import numpy as np

PARENT='0305258b20bc4439c66dea394832e86359031f97db28c9b400fdb7548f62ed5e'
METHOD='infinite_total_cost_belief_bounds_and_observable_controller'
SCOPE='full_undiscounted_partially_observed_total_cost'
B=1024
HIDDEN=np.array([[[24,1],[2,23]],[[19,1],[1,19]]],'i8')
SENSOR=np.array([[2,3],[4,9]],'i8')
DEN=[5,12]


def generate(smoke=False):
    s=8 if smoke else 1024
    d=dict(problem='P0540',case='SMOKE' if smoke else 'H001',levels=s,public_modes=s*s,initial_hidden_prior='1/2',
           initial_observation='Public mode is observed uniformly; initial binary indication has accuracy 3/4. Every mode and both initial signals are positive probability.',
           survival='1/2',discount=1,closing='On non-survival close with cost 1 or 2 by source hidden state, then move to zero absorbing cost.',
           scope=SCOPE,source_difference='One finite mixed-observability instantiation of the general Borel POMDP. Backlog and maintenance congestion become observed components of the state, while machine condition remains hidden. Actions move between public modes and change the full-rank health transition and informative signal kernel. Costs are synthetic, nonnegative. Independent absorption gives a finite undiscounted total cost.',
           declared_prior='Uniform public coordinates and independent uniform hidden condition',frozen_parent_sha256=PARENT)
    step=np.arange(s,dtype='i4')
    return d,dict(backlog=step,congestion=step.copy(),transition_numerators=HIDDEN,signal_one_numerators=SENSOR,signal_denominators=np.asarray(DEN,'i8'),
                  # Action-specific public shocks respectively increase backlog/release congestion, or complete backlog/add maintenance congestion.
                  public_moves=np.array([[[1,0],[0,-1]],[[-1,0],[0,1]]],'i1'),
                  cost_coefficients=np.array([[[B,0,0],[4*B,0,2]],[[4*B,2,0],[B,0,0]]],'i4'),
                  closing_cost=np.array([B,2*B],'i4'))




def dimensions(d):
    n=d['public_modes']
    return dict(variables=2*n,constraints=2*n,reachable_public_modes=n,strictly_positive_initial_histories=2*n,
                variable_count='One independent probability of action 1 at every initially observed mode and binary indication. Later histories omitted.',
                constraint_count='Both source Bellman action inequalities at reachable posterior 1/4 per public mode, each coupled to positive-probability future beliefs. An independent count gives 2N binary-action simplex normalizations in the original policy description. The two counts are not added.')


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


def lower_backup(a,g,scale,J,geom,kern):
    loc,cost=geom;gs=np.arange(g+1);choices=[]
    for act in range(2):
        D,channels=kern[act];mu=(g-gs)*a['closing_cost'][0]+gs*a['closing_cost'][1]
        total=2*D*scale*(2*(cost[act][0][:,None]*(g-gs)+cost[act][1][:,None]*gs)+mu)
        for idx in loc[act]:
            part=J[idx].astype('i8')
            for left,right,lw,rw,near,M in channels:total+=part[:,left]*lw+part[:,right]*rw
        choices.append(total//(4*g*D))
    return np.minimum(*choices),np.asarray(choices[1]<choices[0],'u1')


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


def roots(d,g,scale,matrix,upper=False):
    n=d['public_modes'];k=g//4;l=3*k
    if not upper:return F(int(matrix[:,k].sum(dtype='i8'))+int(matrix[:,l].sum(dtype='i8')),2*n*scale*B)
    val=3*int(matrix[:,k,0].sum(dtype='i8'))+int(matrix[:,k,1].sum(dtype='i8'))+int(matrix[:,l,0].sum(dtype='i8'))+3*int(matrix[:,l,1].sum(dtype='i8'))
    return F(val,8*n*scale*B)


def blocks(n,g):
    width=max(256,min(n,32768//(g+1)))
    return (np.arange(i,min(n,i+width),dtype='i4') for i in range(0,n,width))


def verify(d,a,g,scale,M,policy=None):
    if g%4 or not 4<=g<=128 or not 1<=scale<=4096:raise ValueError('Unsupported rational witness')
    upper=policy is not None;n=d['public_modes'];shape=(n,g+1,2) if upper else (n,g+1)
    if M.shape!=shape or M.dtype.kind not in 'iu' or M.min()<0 or M.max()>18*B*scale:raise ValueError('Invalid table range')
    if upper and (policy.shape!=shape[:2] or policy.dtype.kind not in 'iu' or np.any(policy>1)):raise ValueError('Invalid finite controller')
    kernel=outcomes(a,g)
    for ix in blocks(n,g):
        geom=geometry(d,a,ix)
        if upper:
            if np.any(M[ix]<upper_backup(a,g,scale,M,policy[ix],geom,kernel)):raise ValueError('Controller supersolution violation')
        elif np.any(M[ix]>lower_backup(a,g,scale,M,geom,kernel)[0]):raise ValueError('Lower-information-relaxation violation')
    return roots(d,g,scale,M,upper)
