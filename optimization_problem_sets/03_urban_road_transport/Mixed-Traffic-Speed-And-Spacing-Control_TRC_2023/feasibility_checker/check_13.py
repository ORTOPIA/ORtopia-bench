"""All equality/box rows and original quadratic objective of equation (50)."""
import numpy as np
from group_04_21_common import Rows, decisions, failure, number, require, solver
SOURCE_PATH = None


def convoy_records(d):
    import hashlib
    import numpy as np
    from scipy.signal import lfilter
    if (d['n'],d['T_ini'],d['N'],d['m_i'])!=(2,1,1,{'1':1,'2':1}) or d['T_i']['1']!=d['T_i']['2'] or d['T_i']['1']<14:raise ValueError('connected convoy dimensions')
    seed=d['metadata']['seed'];trajectory=d['trajectory']
    if trajectory!={'encoding':'bounded_position_excitation_v1','seed':seed,'sample_time':.25,'following_gain':.5,'equilibrium_speed':20,'equilibrium_spacing':20}:raise ValueError('physical trajectory specification')
    if min(d[q] for q in ('omega_v','omega_s','omega_u'))<=0 or any(min(d[q].values())<=0 for q in ('lambda_g','lambda_y')):raise ValueError('positive source QP weights required')
    def samples(L,label):
        raw=hashlib.shake_256(('convoy-field/'+str(seed)+'/'+label).encode()).digest((L+3)*10)
        signals=(np.frombuffer(raw,dtype=np.uint8).reshape(10,L+3).astype(float)-127.5)/128.
        # A bounded position perturbation generates CAV and lead speeds. The
        # corresponding accelerations and following-vehicle response satisfy
        # the same integrating CAV and first-order HDV equations as the source.
        pos=signals[:3]/64.;vel=np.diff(pos,axis=1)/.25;cav=vel[1:];controls=np.diff(cav,axis=1)/.25
        hdv=np.array([np.r_[0.,lfilter([.5],[1.,-.5],v[:-1])] for v in cav]);lead=np.vstack([vel[0],hdv[0]])
        gap=np.column_stack([np.zeros(2),.25*np.cumsum((lead-cav)[:,:-1],axis=1)])
        hgap=np.column_stack([np.zeros(2),.25*np.cumsum((cav-hdv)[:,:-1],axis=1)])
        measured=np.stack((cav[:,:L]+signals[3:5,:L]/64.,hdv[:,:L]+signals[5:7,:L]/64.,gap[:,:L]+signals[7:9,:L]/64.),axis=1)
        ref=np.vstack((vel[0,:L]+signals[9,:L]/64.,measured[0,1]))
        if min(np.min(20+gap),np.min(20+hgap),np.min(20+measured),np.min(20+ref))<=1:raise ValueError('nonphysical speed or spacing')
        return controls[:,:L],ref,measured
    U,E,Y=samples(d['T_i']['1'],'offline');ui,ei,yi=samples(1,'online');features=[];quality=[]
    for k in range(2):
        F=np.vstack((U[k,:-1],E[k,:-1],E[k,1:],Y[k,:,:-1],Y[k,:,1:],U[k,1:]))
        H=np.lib.stride_tricks.sliding_window_view(U[k],6).T
        eig=np.linalg.eigvalsh(H@H.T);ratio=float(np.sqrt(eig[0]/eig[-1]));
        if not ratio>=1e-4 or np.linalg.matrix_rank(F[[0,1,2]]@F[[0,1,2]].T)!=3:raise ValueError('insufficient persistent excitation or affine rank')
        features.append(F);quality.append(ratio)
    return features,ui[:,0],ei[:,0],yi[:,:,0],quality


def verify_convoy(d,res):
    import math,base64,zlib
    import numpy as np
    F,ui,ei,yi,quality=convoy_records(d);s=res['variables'];cols=F[0].shape[1];tol=1e-6
    require(s['encoding']=='source_Hankel_columns_binary64','unknown source column encoding')
    unpack=lambda a:np.frombuffer(zlib.decompress(base64.b64decode(a,validate=True)),dtype='<f8').reshape(2,cols)
    g=unpack(s['g']);z=g if s['z']=={'same_as':'g'} else unpack(s['z']);space=np.array(s['tilde_s']);control=np.array(s['u'])
    require(np.isfinite(g).all() and np.isfinite(z).all() and np.max(np.abs(g-z))<tol,'original g=z copy constraints')
    require(space.shape==control.shape==(2,) and (space>=d['spacing_error_min']-tol).all() and (space<=d['spacing_error_max']+tol).all() and (control>=d['acceleration_min']-tol).all() and (control<=d['acceleration_max']+tol).all(),'spacing and acceleration boxes')
    yy=[F[k]@g[k] for k in range(2)];val=0.;G=np.zeros((20,20));linear=np.zeros(20);constant=0.
    for k,(matrix,y) in enumerate(zip(F,yy)):
        ly=d['lambda_y'][str(k+1)];lg=d['lambda_g'][str(k+1)]
        require(max(abs(y[0]-ui[k]),abs(y[1]-ei[k]),abs(y[8]-space[k]),abs(y[9]-control[k]))<tol,'observed past and reconstructed continuous controls')
        val+=lg*np.dot(g[k],g[k])+ly*np.sum((y[3:6]-yi[k])**2)+d['omega_v']*(y[6]**2+y[7]**2)+d['omega_s']*y[8]**2+d['omega_u']*y[9]**2
        sl=slice(10*k,10*k+10);diag=[0,0,0,ly,ly,ly,d['omega_v'],d['omega_v'],d['omega_s'],d['omega_u']]
        G[sl,sl]=lg*np.linalg.inv(matrix@matrix.T)+np.diag(diag);linear[10*k+3:10*k+6]=-ly*yi[k];constant+=ly*np.dot(yi[k],yi[k])
    require(max(abs(yy[0][2]),abs(yy[1][2]-F[0][7]@z[0]))<tol,'original lead reference and coupled neighbor equality')
    if 'objective_value' in res:require(math.isfinite(float(res['objective_value'])) and abs(res['objective_value']-val)<max(1e-8,tol*abs(val)),'four-part quadratic objective')
    # Fg=y implies ||g||² >= y.T*(F F.T)^(-1)*y. Dropping the two physical
    # boxes then gives a valid lower bound on the original strictly convex QP.
    A=np.zeros((6,20));A[np.arange(5),[0,1,10,11,2]]=1.;A[5,12]=1.;A[5,7]=-1.
    mat=np.block([[G,A.T],[A,np.zeros((6,6))]]);rhs=np.r_[-linear,ui[0],ei[0],ui[1],ei[1],0.,0.];y=np.linalg.solve(mat,rhs)[:20]
    bound=y@G@y+2*linear@y+constant
    if res.get('status')=='OPTIMAL':require(abs(val-bound)<max(2e-8,1e-5*abs(val)),'unconstrained lower bound on original feasible objective')
    return {'passed':True,'objective':float(val),'evidence':{'source_lower_bound':float(bound),'tested_equalities':2*cols+10,'excitation_ratios':quality}}


def check(data,result,source_path=None):
    try:
        if data.get('metadata',{}).get('layout')=='connected_long_record_DeeP':return verify_convoy(data,result)
        source=solver(__file__,source_path or SOURCE_PATH)
        source.np=np
        c=source.validate_instance(data,{})
        x=decisions(result);rows=Rows()
        require(set(x)=={'g','z','tilde_s','u'},'Exactly the four original variable families are required')
        keys=set(c['subsystems'])
        for family in x:require(isinstance(x[family],dict) and set(x[family])==keys,'Wrong subsystem domain: '+family)
        values={family:{} for family in x}
        sc=c['scalars'];N=c['N'];objective=0.0
        for key,item in c['subsystems'].items():
            for family in x:
                seq=x[family][key];length=item['d'] if family in ('g','z') else N
                require(isinstance(seq,list) and len(seq)==length,'Wrong vector dimension: '+family+'.'+key)
                values[family][key]=np.array([number(v) for v in seq])
            g,z,s,u=(values[f][key] for f in ('g','z','tilde_s','u'))
            for j,(left,right) in enumerate(zip(g,z)):rows.eq(f'50b[{key},{j}]',float(left),float(right))
            for j,(left,right) in enumerate(zip(item['A_g']@g,item['b_g'])):rows.eq(f'46[{key},{j}]',float(left),float(right))
            yf=item['Y_f']@g;uf=item['U_f']@g
            for a in range(N):
                rows.eq(f'50d[{key},{a}]',float(yf[a*item['q']+item['q']-1]),float(s[a]))
                rows.eq(f'50e[{key},{a}]',float(uf[a]),float(u[a]))
                rows.domain(f'spacing[{key},{a}]',float(s[a]),sc['spacing_error_min'],sc['spacing_error_max'])
                rows.domain(f'acceleration[{key},{a}]',float(u[a]),sc['acceleration_min'],sc['acceleration_max'])
            weights=np.tile([sc['omega_v']]*(item['m']+1)+[sc['omega_s']],N)
            past_error=item['Y_p']@g-np.array(data['y_ini'][key],dtype=float)
            objective+=float(yf@(weights*yf)+sc['omega_u']*(uf@uf)+float(data['lambda_g'][key])*(g@g)+float(data['lambda_y'][key])*(past_error@past_error))
        for i,j in c['index_sets']['neighbor_pairs']:
            key,next_key=str(i),str(j);item=c['subsystems'][key]
            left=c['subsystems'][next_key]['E_f']@values['g'][next_key]
            right=item['Y_f']@values['z'][key]
            for a in range(N):rows.eq(f'50c[{key},{next_key},{a}]',float(left[a]),float(right[a*item['q']+item['m']]))
        return rows.finish(objective,result,formulation='equation (50), author-supported m_i+1 velocity weights and complete horizon expansion',objective_constant_included=True)
    except Exception as exc:
        return failure(exc)
