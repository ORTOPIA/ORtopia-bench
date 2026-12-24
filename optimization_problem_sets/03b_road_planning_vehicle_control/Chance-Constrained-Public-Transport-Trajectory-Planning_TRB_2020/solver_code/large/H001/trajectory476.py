"""Signal shockwaves, common approach, and bounded trajectory search for P0476."""
from fractions import Fraction
import hashlib,io,json
from pathlib import Path
from zipfile import ZipFile,ZipInfo
import numpy as np

PARENT='3aeb3d9eab3b128200c69d0e5db5f59928204b4213e333df0089eb666452e195'
METHOD='nonanticipative_bus_trajectory_with_exact_wave_replay'
SCOPE='table_one_shockwaves_two_stage_multisignal_extension'


def generate(small=False):
    states=12 if small else 8192;N=144;prefix=12
    rng=np.random.default_rng(47620261211)
    # A prediction to the next bus stop, with three independently timed intersections.
    # Distinct messages report downstream timing and an empirical four-atom count law.
    lights=np.array([322,652,908],'i2');destination=1152
    period=rng.integers(48,76,(states,3),dtype='i2')
    red=rng.integers(17,29,(states,3),dtype='i2');phase=rng.integers(0,100,(states,3),dtype='i2')%period
    base=rng.integers(3,8,(states,3),dtype='i2');counts=np.stack([base,base+2,base+5,base+8],axis=-1)
    # Enough green time for the wave to clear before the next red, even for the highest count.
    # Increase period, keeping every arrival below saturation.
    period=np.maximum(period,red*2+14).astype('i2');phase%=period
    t=np.arange(1,N+1)
    target=np.interp(t,[1,23,46,70,88,120,144],[0,186,388,596,745,962,destination]).round().astype('i2')
    q=rng.choice([1,2,4],N).astype('i2');r=rng.choice([1,2,4],N).astype('i2')
    d=dict(problem='P0476',case='SMOKE' if small else 'H001',scenarios=states,periods=N,common_periods=prefix,
           probability='uniform observation states and four equiprobable count atoms conditional on each observed traffic message',
           chance_level='3/4',delta_t=2,driver_tau=2,legal_speed=14,critical_speed=10,terminal_epsilon=2,destination=destination,
           initial_position=0,initial_speed=0,objective='Expected equation (33), retaining the omitted position-error constant exactly as in equation (28).',
           model_scope=SCOPE,source_difference='Table 1/Fig. 3 undersaturated signal polygons resolve the printed (29)-(30) inconsistent cycle references and jam/discharge labels. Three signal approaches and one new forecast observation after the common approach extend the single-horizon source. Each subsequent control depends only on that observation. All position/velocity trajectories are continuous in the mathematical problem. Controls throughout the horizon obey the legal and bottleneck cap. Strict region and terminal inequalities are used.',
           frozen_parent_sha256=PARENT)
    return d,dict(light=lights,period=period,red=red,phase=phase,count=counts,reference=target,Q=q,R=r)




def dimensions(d):
    n=d['periods'];common=d['common_periods'];w=d['scenarios']
    # The controls alone qualify, even discarding each final fixed zero. Count each
    # approach once. Position updates after the branching epoch alone provide >1M
    # distinct multi-variable constraints, excluding all wave/speed/terminal rows.
    controls=common+w*(n-common-1)
    updates=w*(n-common-1)
    return dict(variables=controls,constraints=updates,continuous_control_lower_bound=controls,
                noninitial_position_update_lower_bound=updates,shared_controls=common,forecast_states=w)


def wave_flags(x,phase,red,period,count,light):
    """Exact integer-coordinate replay of Table 1, with distances measured upstream."""
    s=phase.astype('i8');red=red.astype('i8');T=period.astype('i8');count=count.astype('i8')
    D=light-x;A=20*count;B=3*T-2*count  # q-wave magnitude A/B, equations (1), (15).
    upstream=D>0
    # r..t_s: partition the queue at the discharge front. After t_s the
    # departure wave closes the discharge polygon at the stop line.
    jam=upstream&(D*B<A*s)&(D>5*(s-red))
    discharge=upstream&(D<5*(s-red))&((D+10*s)*(5*B-A)<5*red*(A+10*B))
    return jam,discharge


def region_tables(t,a,ids):
    T=a['period'][ids].astype('i8');r=a['red'][ids].astype('i8');offset=a['phase'][ids].astype('i8')
    # With equally probable, increasing integer arrival counts these regions
    # are nested: the second-smallest count has >=3/4 probability of membership.
    # The independent validator directly counts all four polygons at each sample.
    q=a['count'][ids,:,1].astype('i8');A=20*q;B=3*T-2*q
    phase=(2*t+offset)%T
    jam_limit=(A*phase-1)//B
    front=5*(phase-r)
    depart=(5*r*(A+10*B)-1)//(5*B-A)-10*phase
    return np.maximum(front+1,1),jam_limit,np.minimum(front-1,depart)


def tables(d,a,ids):
    return tuple(np.stack(parts,axis=0).astype('i2') for parts in zip(*(region_tables(t,a,ids) for t in range(1,d['periods']+1))))


def travel(d,a,ids,param,common,tab=None,record=False):
    """Simulate only the feasible policy search family; full bounds retain continuous controls."""
    n=d['periods'];c=d['common_periods'];goal=d['destination'];L=a['light'][None,:]
    if tab is None:tab=tables(d,a,ids)
    size=len(ids);pos=np.zeros(size,'i4');v=np.zeros(size,'i4');cost=np.zeros(size,'i8')
    if record:path=np.empty((size,n),'i2');speeds=np.empty_like(path)
    for t in range(n):
        pos+=2*v;ref=int(a['reference'][t])
        dist=L-pos[:,None];low,high,crit=(u[t] for u in tab)
        jam=np.any((low<=dist)&(dist<=high),axis=1);dis=np.any((dist>=1)&(dist<=crit),axis=1)
        if np.any(jam&dis):raise ValueError('Incompatible simultaneous signal regions')
        if t<c:v=np.full(size,int(common[t]),'i4')
        else:
            # Intensity, preview length, and a timetable lead vary by observed situation.
            ahead=np.minimum(n-1,t+param[:,1])
            desired=(a['reference'][ahead].astype('i4')+param[:,2]-pos)//(2*np.maximum(1,ahead-t))
            desired=np.clip(desired,1,param[:,0])
            # At the end, close the remaining gap and brake at the stop.
            cruise=np.where(n-t<=param[:,3],param[:,0],desired)
            v=np.minimum(cruise,np.maximum(0,(goal-pos)//2))
            v=np.where(jam,0,np.where(dis,10,v))
            if t==n-1:v[:]=0
        cost+=int(a['Q'][t])*((pos.astype('i8')-ref)**2-ref**2)+int(a['R'][t])*v.astype('i8')**2
        if record:path[:,t]=pos;speeds[:,t]=v
        if t<c and (np.any(jam&(v!=0)) or np.any(dis&(v!=10))):raise ValueError('Infeasible common approach')
    feasible=(abs(pos-goal)<d['terminal_epsilon'])
    if record:return cost,feasible,path,speeds
    return cost,feasible


def raw_wave_replay(d,a,ids,path,velocity):
    pos=np.zeros(len(ids),'i8');speed=np.zeros(len(ids),'i8');total=np.zeros(len(ids),'i8')
    jam_cells=dis_cells=0;mass_sensitive=0
    for k in range(d['periods']):
        pos+=2*speed;new=velocity[:,k].astype('i8')
        if np.any(pos!=path[:,k]) or np.any(new<0) or np.any(new>d['legal_speed']):raise ValueError('Bus dynamics or speed cap failed')
        jmass=np.zeros((len(ids),len(a['light'])),'i2');cmass=np.zeros_like(jmass)
        phase=(2*(k+1)+a['phase'][ids])%a['period'][ids]
        for scenario in range(4):
            j,c=wave_flags(pos[:,None],phase,a['red'][ids],a['period'][ids],a['count'][ids,:,scenario],a['light'])
            jmass+=j;cmass+=c
        jam=(jmass>=3).any(axis=1);dis=(cmass>=3).any(axis=1)
        if np.any(jam&(new!=0)) or np.any(dis&(new!=10)):raise ValueError('Raw four-atom chance implication failed')
        jam_cells+=int(jam.sum());dis_cells+=int(dis.sum());mass_sensitive+=int(np.count_nonzero(((jmass>0)&(jmass<4))|((cmass>0)&(cmass<4))))
        speed=new;ref=int(a['reference'][k]);total+=int(a['Q'][k])*((pos-ref)**2-ref**2)+int(a['R'][k])*speed**2
    if np.any(speed) or np.any(abs(pos-d['destination'])>=d['terminal_epsilon']):raise ValueError('Strict terminal bound failed')
    return total,dict(jam_cells=jam_cells,discharge_cells=dis_cells,partial_mass_cells=mass_sensitive)


def lower(d,a):
    # Relax all traffic, capacity, terminal location and information constraints.
    # With tau=dt=2, x1=0, u_k=(x_(k+1)-x_k)/2. The free position Hessian is
    # >= min(Q) I. A gradient norm at any rational vector gives a global bound.
    from scipy.linalg import solve_banded
    n=d['periods'];Q=a['Q'].astype('i8');R=a['R'].astype('i8');ref=a['reference'].astype('i8')
    diag=Q.astype(float);diag[1:]+=R[:-1]/4;diag[:-1]+=R[:-1]/4
    band=np.zeros((3,n-1));band[1]=diag[1:];band[0,1:]=-R[1:-1]/4;band[2,:-1]=-R[1:-1]/4
    scale=1<<12;z=np.r_[0,np.rint(solve_banded((1,1),band,(Q*ref)[1:])*scale).astype('i8')]
    error=z-scale*ref;u=np.diff(z);grad4=4*Q*error
    grad4[1:]+=R[:-1]*u;grad4[:-1]-=R[:-1]*u
    val8=4*sum(int(q)*(int(e)**2-(int(k)*scale)**2) for q,e,k in zip(Q,error,ref))+sum(int(r)*int(v)**2 for r,v in zip(R,u))
    return Fraction(val8,8*scale**2)-Fraction(sum(int(x)**2 for x in grad4[1:]),32*int(Q.min())*scale**2)
