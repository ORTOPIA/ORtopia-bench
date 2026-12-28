"""Rational KKT plus the original (strict) timing, traffic geometry, and state equations."""
from fractions import Fraction as F
import json,hashlib
from pathlib import Path
import math
if not __debug__:
    raise RuntimeError('Certificate checking requires assertions enabled')
def read(p):return json.loads(p.read_bytes())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def dump(p,d):p.parent.mkdir(exist_ok=True,parents=True);p.write_text(json.dumps(d,indent=2)+'\n','utf8')
def linear(A,b):
    n=len(b);z=[list(row)+[b[i]] for i,row in enumerate(A)]
    for k in range(n):
        pivot=z[k][k];assert pivot>0
        for j in range(k+1,n):
            ratio=z[j][k]/pivot
            if ratio:
                for c in range(k,n+1):z[j][c]-=ratio*z[k][c]
    sol=[F(0)]*n
    for j in reversed(range(n)):sol[j]=(z[j][-1]-sum(z[j][k]*sol[k] for k in range(j+1,n)))/z[j][j]
    return sol
def unpack_grid(data,count,dtype):
    import base64,zlib
    import numpy as np
    size=count*np.dtype(dtype).itemsize
    stream=zlib.decompressobj()
    raw=stream.decompress(base64.b64decode(data,validate=True),size+1)
    if len(raw)!=size or not stream.eof or stream.unused_data:raise ValueError("Wrong grid length")
    return np.frombuffer(raw,dtype=dtype)


def grid_reference(d):
    import numpy as np
    n=d["N"]
    if type(n) is not int or n<5:raise ValueError("Invalid trajectory horizon")
    if (d["Q_diagonal"],d["R_diagonal"],d["fixed_probability_levels"])!=({"repeat":1,"count":n},{"repeat":"1/2","count":n},{"repeat":"7/10","count":n}):raise ValueError("Invalid grid weights or quantiles")
    ref=d["reference_positions"]
    base=d["position_initial"]+2*d["speed_initial"]
    if ref["first_position"]!=base or d["light_position"]-base!=20:raise ValueError("Wrong initial reference")
    steps=unpack_grid(ref["increments_in_eighths"],n-1,"<i2")
    return np.concatenate(([0],np.cumsum(steps,dtype=np.int64)))


def certified_grid_result(d,position,unit=2**20):
    from fractions import Fraction as F
    import numpy as np
    n=d["N"]
    if type(unit)!=int or unit<8 or unit>2**32 or unit&(unit-1):
        raise ValueError('Unsupported dyadic scale')
    ref=grid_reference(d)
    if max(abs(int(ref.min())),abs(int(ref.max())))*(unit//8)>2**53:
        raise ValueError('Scaled reference outside exact range')
    if position.shape!=(n,) or position.dtype.kind!="i" or abs(int(position.min()))>2**53 or abs(int(position.max()))>2**53:raise ValueError("Invalid scaled positions")
    if position[0]!=0:raise ValueError("First position must match measured state")
    delta=np.diff(position)
    if not 0<=int(delta[0])<=2*unit*min(d["speed_limit"],d["bottleneck_speed"]):raise ValueError("Invalid entry velocity")
    if (d["driver_tau"],d["delta_t"],d["eta_time"]-d["start_time"],d["start_time"])!=(2,2,2*n,2*n):raise ValueError("Invalid sampling times")
    eps=F(d["terminal_epsilon"])
    error=position-ref*(unit//8)
    if abs(int(error[-1]))>=eps*unit:raise ValueError("Strict terminal window failed")
    L=d["light_position"];T=d["cycle_duration"];begin,end=d["red_start"],d["red_end"]
    active=d["execution_reading"]=="typed count geometry in (29)-(30)"
    if not active and d["execution_reading"]!="empty deterministic gates":raise ValueError("Unknown traffic interpretation")
    if (begin,end)!=((0,4*n) if active else (5*n,8*n)) or T!=12*n or d["cycle_minus_one_anchor"]!=[begin-T,L]:raise ValueError("Inconsistent signal cycle")
    masses=list(map(F,d["arrival_masses"]));counts=d["arrival_counts"]
    if len(counts)!=2 or len(set(counts))!=2 or any(type(z) is not int for z in counts) or len(masses)!=2 or min(masses)<=0 or sum(masses)!=1 or masses[0]>=F(7,10):raise ValueError("Invalid arrival distribution")
    if [F(d[k]) for k in ("critical_density","jam_density","critical_flow","free_flow_speed","critical_speed")] != [F(1,20),F(3,20),F(1,2),10,10]:raise ValueError("Invalid flow diagram")
    if active and (int(delta[0])!=20*unit or np.min(position[1:])<20*unit):raise ValueError("Discharge velocity or subsequent crossing failed")
    # Each comparison below is affine in t throughout this single signal phase.
    # Endpoint verification covers every physical time step for each arrival count.
    for count in counts:
        rate=F(count,T)
        if not 0<rate<F(1,2):raise ValueError("Invalid count")
        w1=-rate/(F(3,20)-rate/10);w2=F(-5);anchor=begin-T
        ts=(-w1*anchor+w2*end)/(w2-w1)
        for t in (d["start_time"]+2,d["eta_time"]):
            pressure=L+w2*(t-begin);discharge=L+w2*(t-end);queue=L+w1*(t-anchor)
            if t//T!=0 or not anchor<t<ts or L+w2*(t-begin-T)<=L:raise ValueError("Phase or jam gate failed")
            if active and not queue<=pressure<L<=discharge:raise ValueError("Active count gate failed")
            if not active and not pressure>L:raise ValueError("Inactive count gate failed")
        if active and L+w2*(d["start_time"]+2-begin)>=L-20:raise ValueError("Initial position outside the critical sector")
    def sum_squares(a):
        bound=max(abs(int(a.min())),abs(int(a.max())))
        if not bound:return 0
        if bound>=2**31:return sum(int(x)**2 for x in a)
        block=max(1,min(65536,2**62//(bound*bound)))
        return sum(int(np.dot(chunk,chunk)) for i in range(0,len(a),block) for chunk in (a[i:i+block],))
    objective=F(8*sum_squares(error)+sum_squares(delta),16*unit**2)-F(sum_squares(ref),128)
    # The position Hessian is I plus a positive-semidefinite path Laplacian.
    grad8=8*error[1:]+delta
    grad8[:-1]-=delta[1:]
    if active or (delta[0]==0 and grad8[0]>=0) or (delta[0]==20*unit and grad8[0]<=0):
        grad8[0]=0
    gap=F(sum_squares(grad8),128*unit**2)
    return objective,gap


def exact_trajectory_descriptor(d, position):
    """Certify the exact stationary point using an integer residual enclosure."""
    import numpy as np
    n=d['N']
    unit=2**20
    reference=grid_reference(d)*(unit//8)
    increments=np.diff(position)
    if position[0]!=0:
        raise ValueError('Fixed measured position changed')
    vmax=F(2)*min(F(d['speed_limit']),F(d['bottleneck_speed']))
    entry=F(int(position[1]),unit)
    active=d['execution_reading']=='typed count geometry in (29)-(30)'
    if active:
        if entry!=20 or vmax<20:
            raise ValueError('Signal fixes the exact entry increment at 20')
        mode='critical_speed_fixed'
    elif entry==0:
        mode='lower_bound_active'
    elif entry==vmax:
        mode='upper_bound_active'
    else:
        mode='free'
    grad8=8*(position[1:]-reference[1:])+increments
    grad8[:-1]-=increments[1:]
    residual=grad8 if mode=='free' else grad8[1:]
    # Every row of the free Hessian I + (1/8)D^T D has diagonal
    # dominance margin >= 1. The maximum-coordinate row of H e=-r shows
    # ||e||_infinity <= ||r||_infinity in exact rational arithmetic.
    radius=F(int(np.max(np.abs(residual))),8*unit)
    fixed_entry_gradient=F(int(grad8[0]),8*unit)
    minimum_entry_margin=None
    if mode=='free':
        minimum_entry_margin=min(entry,vmax-entry)-radius
        if minimum_entry_margin<0:
            raise ValueError('Exact free entry speed is not enclosed in its source bounds')
    elif mode in ('lower_bound_active','upper_bound_active'):
        signed=(fixed_entry_gradient if mode=='lower_bound_active' else -fixed_entry_gradient)-radius/8
        if signed<0:
            raise ValueError('Exact boundary KKT sign cannot be certified')
        minimum_entry_margin=signed
    crossing_margin=None
    if active:
        # The source endpoint gate verification in certified_grid_result
        # establishes the single critical sector. The first point after the
        # fixed initial critical control is exactly on its open boundary.
        crossing_margin=F(int(np.min(position[2:])),unit)-20-radius
        if crossing_margin<0:
            raise ValueError('Exact point could re-enter the critical sector')
    terminal_margin=F(d['terminal_epsilon'])-abs(F(int(position[-1]-reference[-1]),unit))-radius
    if terminal_margin<=0:
        raise ValueError('Cannot prove that the exact terminal point lies in the source strict window')

    text=lambda value:None if value is None else str(value)
    return dict(encoding='exact_rational_tridiagonal_trajectory_v1',
                positions=dict(domain='physical offset from the measured first position',
                               first=0,second=None if mode=='free' else str(entry),entry_mode=mode,
                               free_equations='(8I + D^T D) p = 8 r in every free coordinate, using the fixed coordinates above',
                               r='the exact cumulative source reference increments in eighths',
                               D='successive position differences'),
                controls='Each desired velocity before the end is the exact corresponding position increment divided by 2; terminal desired velocity is zero.',
                exact_objective=dict(formula='sum_i((p_i-r_i)^2/2) + sum_i((Dp)_i^2/16) - sum_i(r_i^2/2)',
                                     point='unique rational trajectory defined above'),
                enclosure=dict(coordinate_error_upper_bound=str(radius),terminal_slack_lower_bound=str(terminal_margin),
                               entry_or_KKT_slack_lower_bound=text(minimum_entry_margin),
                               crossing_slack_lower_bound=text(crossing_margin)),
                optimality='Positive definite free Hessian, exact stationary equations and source feasible via verified rational residual margins.')


def check_grid_qp(d,submitted):
    import numpy as np
    from fractions import Fraction as F
    n=d["N"]
    if submitted.get("instance_id")!=d["metadata"]["instance_id"] or submitted.get("status") not in ("feasible_with_certified_objective_interval","OPTIMAL_IMPLICIT_EXACT") or submitted.get("position_scale")!=2**20 or submitted.get("terminal_desired_velocity")!=0:raise ValueError("Wrong instance, status or physical units")
    delta=unpack_grid(submitted["position_increment_le64"],n,"<i8")
    if abs(int(delta.min()))>2**30 or abs(int(delta.max()))>2**30:raise ValueError("Invalid position increment")
    obj,gap=certified_grid_result(d,np.cumsum(delta,dtype=np.int64))
    if F(submitted["objective_value"])!=obj or F(submitted["absolute_gap"])!=gap or F(submitted["objective_lower_bound"])!=obj-gap:raise ValueError("Invalid objective certificate")
    report=dict(passed=True,instance_id=submitted["instance_id"],controls_verified=n,traffic_count_sections=2,
                exact_feasible_objective=str(obj),absolute_gap=str(gap))
    expected_exact=lambda:exact_trajectory_descriptor(d,np.cumsum(delta,dtype=np.int64))
    if submitted.get('status')=='OPTIMAL_IMPLICIT_EXACT':
        if submitted.get('exact_solution')!=expected_exact():
            raise ValueError('Incorrect implicit optimum or exact source enclosure')
        report.update(global_optimum_verified=True,
                      exact_solution_encoding=submitted['exact_solution']['encoding'],
                      numeric_objective_semantics='the numeric objective and positive interval belong to the feasible dyadic companion')
    return report


def cert(ip,sp):
    d=read(ip);case=d['metadata']['instance_id'];n=d['N'];base=d['position_initial']+2*d['speed_initial'];initial=d['position_initial'];active='typed' in d['execution_reading']
    assert d['driver_tau']==d['delta_t']==2 and n==max(5,(d['eta_time']-d['start_time'])//2) and d['eta_time']-d['start_time']==2*n
    if d.get("trajectory_encoding")=="grid_eighths_v1":
        submission=read(sp)
        if submission.get("input_sha256")!=sha(ip):raise ValueError("Input hash mismatch")
        if 'positions' in submission and 'position_increment_le64' not in submission:
            import numpy as np
            if (submission['instance_id']!=case or len(submission['positions'])!=n
                    or len(submission['desired_speed'])!=n):raise ValueError('Physical trajectory dimensions')
            # Scale the submitted binary64 values exactly; never snap them
            # to the registered companion's coarser 2**20 grid.
            x=[F(v)-base for v in submission['positions']]
            u=[F(v) for v in submission['desired_speed']]
            if u[-1]!=0 or any(b-a!=2*v for a,b,v in zip(x,x[1:],u)):
                raise ValueError('Trajectory and control consistency')
            unit=max(8,max(v.denominator for v in x))
            if unit>2**32 or unit&(unit-1) or any(unit%v.denominator or abs(v)*unit>2**53 for v in x):
                raise ValueError('Unsupported coordinate scale')
            obj,gap=certified_grid_result(d,np.asarray([int(v*unit) for v in x],dtype=np.int64),unit=unit)
            return dict(passed=True,feasibility_passed=True,objective=float(obj),objective_exact=str(obj),
                        absolute_gap=str(gap),objective_lower_bound=str(obj-gap),controls_verified=n,
                        objective_sense='min',optimality_passed=True if not gap else None)
        return check_grid_qp(d,submission)
    ref=list(map(F,d['reference_positions']));q=list(map(F,d['Q_diagonal']));r=list(map(F,d['R_diagonal']));D=[x-base for x in ref]
    assert min(q)>0 and min(r)>0
    H=[[4*sum(q[max(i,j)+1:])+(r[i] if i==j else 0) for j in range(n)] for i in range(n)]
    c=[-2*sum(q[k]*D[k] for k in range(j+1,n)) for j in range(n)]
    def get(fix):
        vs=[F(0)]*n;vs[0]=F(0) if fix is None else fix
        free=list(range(0 if fix is None else 1,n-1))
        A=[[H[j][k] for k in free] for j in free];b=[-c[j]-(0 if fix is None else H[j][0]*fix) for j in free]
        for j,val in zip(free,linear(A,b)):vs[j]=val
        return vs
    vmax=F(min(d['bottleneck_speed'],d['speed_limit']))
    uncon=get(None);limited=min(vmax,max(0,uncon[0]))
    u=get(vmax) if active else (uncon if uncon[0]==limited else get(limited))
    grad=[c[i]+sum(a*v for a,v in zip(row,u)) for i,row in enumerate(H)]
    assert all(grad[j]==0 for j in range(1,n-1)) and u[-1]==0 and 0<=u[0]<=vmax
    if not active:assert (u[0]==vmax and grad[0]<=0) or (u[0]==0 and grad[0]>=0) or grad[0]==0
    # H is positive definite: R is strictly positive and the other Gram term is PSD.
    val=sum(t*z for t,z in zip(c,u))+sum(z*sum(h*v for h,v in zip(row,u)) for z,row in zip(u,H))/2
    def positions(v):return [F(base)+2*sum(v[:k]) for k in range(n)]
    pos=positions(u)
    assert abs(ref[-1]-pos[-1])<F(d['terminal_epsilon'])
    L=F(d['light_position']);T=d['cycle_duration'];t1=d['red_start'];t2=d['red_end'];b,h=map(F,d['cycle_minus_one_anchor'])
    P=list(map(F,d['arrival_masses']));counts=d['arrival_counts'];assert len(P)==2 and min(P)>0 and sum(P)==1 and P[0]<F(7,10) and all(type(k) is int for k in counts)
    assert d['fixed_probability_levels']==['7/10']*n and b==t1-T and h==L and (t1,t2)==((0,4*n) if active else (5*n,8*n))
    rhoC,rhoJ,QC=map(F,(d['critical_density'],d['jam_density'],d['critical_flow']));vf=F(d['free_flow_speed'])
    sections=[];first=None;positive=0;tq=[]
    for count in counts:
        rate=F(count,T);rh=rate/vf
        assert 0<rate<QC and rh<rhoC<rhoJ
        w1=-rate/(rhoJ-rh);w2=-QC/(rhoJ-rhoC);w3=(QC-rate)/(rhoC-rh);w4=w2
        assert w3==10 and w2==w4==-5
        ts=(-w1*b+w2*t2+h-L)/(w2-w1);ls=w1*(ts-b)+h
        tr=min(F(t1),(-w3*ts+w4*t1+ls-L)/(w4-w3));lr=min(L,w3*(tr-ts)+ls)
        rows=[]
        for k,(x,v) in enumerate(zip(pos,u),1):
            t=d['start_time']+2*k;assert t//T==0 and b<t<ts
            discharge=L+w2*(t-t2);pressure=L+w4*(t-t1);next_pressure=L+w4*(t-t1-T)
            queue=h+w1*(t-b);departure=ls+w3*(t-ts);tq.append(queue)
            # Jam is globally empty from x<L and x>next_pressure>L. For active counts C is (pressure,L) independent of the random tail.
            assert next_pressure>L
            if active:assert pressure<L<=discharge and queue<=pressure
            else:assert pressure>L
            isjam=x<L and x>discharge and x<departure and x>next_pressure
            iscrit=x<L and x>pressure and x>queue and x<discharge
            literal_reverse=x<L and x>pressure and x<queue and x<discharge
            assert not isjam and (not iscrit or v==d['critical_speed'])
            if iscrit:positive+=1;assert not literal_reverse
            if k==1 and active:assert iscrit and x==L-20 and u[0]==10
            if k==2 and active:assert x==L and not iscrit
            rows.append([str(pressure),str(discharge),str(queue),bool(iscrit)])
        sections.append({'count':count,'w':[str(z) for z in (w1,w2,w3,w4)],'ts_ls_tr_lr':[str(z) for z in (ts,ls,tr,lr)],'gates':rows})
    assert tq[0]!=tq[n] and (positive==2 if active else positive==0)

    submitted=read(sp)
    assert submitted['instance_id']==case and submitted['status']=='OPTIMAL'
    assert len(submitted['desired_speed'])==len(submitted['positions'])==n
    assert submitted['input_sha256']==sha(ip)
    close=lambda x,y,tol: type(y) in (int,float) and math.isfinite(y) and abs(float(x)-y)<=tol
    assert close(val,submitted['objective_value'],1e-6)
    if 'native_bound' in submitted:assert close(val,submitted['native_bound'],1e-6)
    assert all(close(a,b,2e-6) for a,b in zip(u,submitted['desired_speed']))
    assert all(close(a,b,2e-6) for a,b in zip(pos,submitted['positions']))
    return dict(passed=True,instance_id=case,exact_objective=str(val),controls_verified=n,traffic_count_sections=len(counts),
                terminal_strict_slack=str(F(d['terminal_epsilon'])-abs(ref[-1]-pos[-1])))
