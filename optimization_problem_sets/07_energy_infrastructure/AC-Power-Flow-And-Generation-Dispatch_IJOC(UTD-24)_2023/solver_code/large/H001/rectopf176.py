"""Single-grid, lossy rectangular AC optimal power flow with costs on real generators."""
import numpy as np
from scipy import sparse

from core import csc_model




def structure(d,a):
    from scipy.sparse.csgraph import connected_components
    n=d['buses']
    u,v=a['origin'],a['destination']
    mask=np.ones(n,dtype=bool)
    mask[a['generator_bus']]=False
    graph=sparse.coo_matrix((np.ones(len(u),dtype='u1'),(u,v)),shape=(n,n))
    return dict(single_connected_mesh=bool(connected_components(graph,directed=False,return_labels=False)==1 and len(u)>=n),
                nonperiodic_bus_attributes=bool(len(np.unique(a['demand']))==n),
                nonperiodic_line_attributes=bool(len(np.unique(a['G']))==len(u)),
                pure_load_buses_force_transfer=bool(mask.any() and np.all(a['demand'][mask]>0) and np.all(a['shunt_g']>=0)),
                strictly_positive_line_losses=bool(np.all(a['G']<0) and np.all(a['B']>0)),
                strictly_increasing_nonidentical_costs=bool(np.all(a['quadratic']>0) and np.all(a['marginal']>0)
                    and len(np.unique(a['marginal']))==len(a['marginal'])),
                finite_both_end_thermal_and_angle_limits=bool(np.all(a['rating_from']>0) and np.all(a['rating_to']>0)
                    and np.all(a['angle_lo']<0) and np.all(a['angle_hi']>0)),
                total_active_capacity_margin=bool(a['pmax'].sum()>a['demand'].sum()))


def dimensions(d):
    n,e,g=d['buses'],d['physical_branches'],d['generator_buses']
    return dict(original_decision_variables=2*n+4*e+2*g,variables=3*n+6*e+2*g,
                linear=2*n+6*e,quadratic=n+4*e,constraints=3*n+10*e)


def linear(d,a):
    n,e,g=d['buses'],d['physical_branches'],d['generator_buses']
    u,v=a['origin'],a['destination']
    gi=a['generator_bus'];bus=np.arange(n,dtype='i4');edge=np.arange(e,dtype='i4')
    index={};lower=[];upper=[];objective=[];nc=0
    def var(name,size,lo,hi,c=0.):
        nonlocal nc
        indices=np.arange(nc,nc+size,dtype='i4');nc+=size
        index[name]=indices
        lower.append(np.broadcast_to(lo,(size,)));upper.append(np.broadcast_to(hi,(size,)))
        objective.append(np.broadcast_to(c,(size,)))
        return indices
    vlo,vhi=a['vmin'],a['vmax']
    eref=-vhi.copy();eref[0]=vlo[0]
    fl=-vhi.copy();fh=vhi.copy();fl[0]=fh[0]=0.
    var('real',n,eref,vhi);var('imag',n,fl,fh)
    w=var('w',n,vlo*vlo,vhi*vhi)
    vprod=vhi[u]*vhi[v]
    dot=var('dot',e,0.,vprod);cross=var('cross',e,-vprod,vprod)
    pf=var('pf',e,-a['rating_from'],a['rating_from']);qf=var('qf',e,-a['rating_from'],a['rating_from'])
    pt=var('pt',e,-a['rating_to'],a['rating_to']);qt=var('qt',e,-a['rating_to'],a['rating_to'])
    pg=var('pg',g,0,a['pmax'],a['marginal']);qg=var('qg',g,a['qmin'],a['qmax'])
    rr=[];cc=[];vv=[]
    def put(row,col,value):
        rr.append(row);cc.append(col);vv.append(np.broadcast_to(value,row.shape))
    put(bus,w,-a['shunt_g']);put(gi,pg,1.);put(u,pf,-1.);put(v,pt,-1.)
    put(n+bus,w,a['shunt_h']);put(n+gi,qg,1.);put(n+u,qf,-1.);put(n+v,qt,-1.)
    G,B=a['G'],a['B']
    for k,(flow,local,cw,cd,cn) in enumerate(((pf,u,G,-G,-B),(qf,u,-B,B,-G),
                                               (pt,v,G,-G,B),(qt,v,-B,B,G))):
        row=2*n+k*e+edge
        put(row,flow,1.);put(row,w[local],cw);put(row,dot,cd);put(row,cross,cn)
    lo=2*n+4*e+edge;hi=lo+e
    put(lo,dot,a['angle_lo']);put(lo,cross,-1.)
    put(hi,dot,-a['angle_hi']);put(hi,cross,1.)
    nr=2*n+6*e
    matrix=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),
                             shape=(nr,nc)).tocsc()
    rhs=np.r_[a['demand'],a['reactive_demand'],np.zeros(6*e)]
    sense=np.r_[np.full(nr-2*e,b'='),np.full(2*e,b'<')]
    return matrix,np.concatenate(objective),sense,rhs,np.concatenate(lower),np.concatenate(upper),index


def build(env,d,a):
    mat,cost,sense,rhs,lower,upper,index=linear(d,a)
    pg=index['pg']
    model=csc_model(env,mat,cost,sense,rhs,np.full(len(cost),b'C'),ub=upper,lb=lower,
                    qobj=(a['quadratic'],(pg,pg)))
    del mat
    model.ObjCon=float(a['fixed'].sum())
    model.Params.NonConvex=2
    model.Params.FeasibilityTol=1e-8
    model.Params.OptimalityTol=1e-8
    variables=model.getVars()
    def block(key):
        b=index[key];return variables[b[0]:b[-1]+1]
    re,im=block('real'),block('imag')
    for real,imag,w in zip(re,im,block('w')):
        model.addQConstr(real*real+imag*imag==w)
    for u,v,dot,cross in zip(a['origin'],a['destination'],block('dot'),block('cross')):
        er,ei,fr,fi=re[u],im[u],re[v],im[v]
        model.addQConstr(er*fr+ei*fi==dot)
        model.addQConstr(fr*ei-er*fi==cross)
    for side,rating in (('f',a['rating_from']),('t',a['rating_to'])):
        for p,q,limit in zip(block('p'+side),block('q'+side),rating):
            model.addQConstr(p*p+q*q<=float(limit*limit))
    def read(vec):
        return {k:vec[index[k]] for k in ('real','imag','pg','qg','pf','qf','pt','qt')}
    return model,None,read


def verify(d,a,s):
    n=d['buses'];e=d['physical_branches'];g=d['generator_buses']
    for name,size in (('real',n),('imag',n),('pg',g),('qg',g),('pf',e),('qf',e),('pt',e),('qt',e)):
        if np.shape(s[name])!=(size,) or not np.isfinite(s[name]).all():
            return dict(passed=False,objective=0.)
    vol=s['real']+1j*s['imag'];u,v=a['origin'],a['destination']
    admittance=-a['G']-1j*a['B']
    current=admittance*(vol[u]-vol[v])
    sf=vol[u]*np.conj(current);st=-vol[v]*np.conj(current)
    injection=(a['shunt_g']-1j*a['shunt_h'])*abs(vol)**2+a['demand']+1j*a['reactive_demand']
    np.add.at(injection,u,sf);np.add.at(injection,v,st)
    gen=a['generator_bus']
    injection[gen]-=s['pg']+1j*s['qg']
    rotation=vol[u]*np.conj(vol[v])
    # A direct complex-phasor evaluation does not use the lifted variables.
    violation=max(float(np.max(np.abs(injection))),float(np.max(abs(s['pf']+1j*s['qf']-sf))),
                  float(np.max(abs(s['pt']+1j*s['qt']-st))),float(abs(s['imag'][0])),
                  *[float(np.max(x)) for x in (a['vmin']-abs(vol),abs(vol)-a['vmax'],
                    abs(sf)-a['rating_from'],abs(st)-a['rating_to'],-rotation.real,
                    a['angle_lo']*rotation.real-rotation.imag,rotation.imag-a['angle_hi']*rotation.real,
                    -s['pg'],s['pg']-a['pmax'],a['qmin']-s['qg'],s['qg']-a['qmax'])])
    objective=float(np.sum(a['quadratic']*s['pg']**2+a['marginal']*s['pg']+a['fixed']))
    return dict(passed=violation<=2e-5,objective=objective,max_physical_residual=violation,
                active_line_loss=float((sf.real+st.real).sum()))
