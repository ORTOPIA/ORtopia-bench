import json,math
from pathlib import Path
import numpy as np
from numba import njit
def data(t):
 d=json.loads(Path('inputs31/P0504-'+t+'/instance.json').read_bytes())
 p=d['base_instance']['parameters'];r=p['system_index'];mu=2.
 h=np.asarray(p['holding_cost'])*d['holding_multipliers']
 lam=np.array([v['a']+v['c']/r for v in p['arrival_rate_family']])
 atom,=p['initial_queue_law']['atoms']
 q=np.floor(np.array(atom['limit'])*r).astype(np.int64)+atom['offset']
 delta=p['discount_rate'];eta=delta/r**2;div=r*delta*d['physical_clock_multiplier']
 cols=[set(np.flatnonzero(v)) for v in np.array(p['incidence']).T]
 children=[[j for j,y in enumerate(cols) if y<x and not any(y<z<x for z in cols)]for x in cols]
 child=np.array([c or [-1,-1] for c in children])
 return h, lam, q, child, eta, div
from net504_149_upper import occupancy
@njit
def fork(a,eta,coef,z,init,dims,passes):
    na,np_,nx,ny=dims
    v=np.zeros((na+1,np_+1,nx+1,ny+1))
    mu=2.;R=a.sum()+2*mu+eta
    old=0.
    for rep in range(passes):
        for i in range(na):
            for j in range(np_):
                for x in range(nx):
                    xm=max(0,x-1)
                    for y in range(ny):
                        t=(a[0]*v[min(i+1,na-1),j,x,y]+a[1]*v[i,min(j+1,np_-1),x,y]+
                           a[2]*v[i,j,min(x+1,nx-1),y]+a[3]*v[i,j,x,min(y+1,ny-1)])
                        f=v[i,j,x,y];m=1.e15
                        if i:
                            m=(v[i-1,j,x,y] if i<na-1 else min(f,v[i-1,j,x,y]))+f
                        if j and (not x or not y):
                            m=min(m,(v[i,j-1,x,y] if j<np_-1 else min(f,v[i,j-1,x,y]))+f)
                        m=min(m,min(v[i,j,xm,y],f)+min(v[i,j,x,max(0,y-1)],f)+coef*z[i+j])
                        v[i,j,x,y]=(t+mu*m)/R
        ans=v[init[0],init[1],init[2],init[3]]
        if rep%12==11:
            if rep>80 and ans-old<1.e-10:break
            old=ans
    return ans,rep+1
def eval0(tier,cap=20,passes=300):
    h,lam,q,ch,eta,div=data(tier)
    par={k:i for i,pair in enumerate(ch)for k in pair if k>=0}
    path=[]
    cache={}
    gains=[];base=0.
    for i,(x,y) in enumerate(ch):
        anc=path[par[i]] if i else []
        path.append(anc+[i])
        def val(ids):return occupancy(lam[ids].sum(),2.,eta,int(q[ids].sum()))
        base+=h[i]*(val(anc+[i])-val(anc))
        if x<0 or len(anc)<2:continue
        coeff=h[x]+h[y]-h[i]
        a=np.array([lam[anc].sum(),lam[i],lam[x],lam[y]])
        init=(int(q[anc].sum()),int(q[i]),int(q[x]),int(q[y]))
        w=sum(a[:2])+2.+eta
        b=4./(w+math.sqrt(w*w-8.*sum(a[:2])))
        z=1.-b**np.arange(4*cap+1)
        key=tuple(a),init,coeff
        if key not in cache:
            cache[key]=fork(a,eta,coeff,z,init,(2*cap,cap,cap,cap),passes)
        v,it=cache[key]
        gains.append(v/div);print(i,v/div,it,flush=True)
    print(tier,base/div,sum(gains),base/div-sum(gains),flush=True)
    return base/div,gains
