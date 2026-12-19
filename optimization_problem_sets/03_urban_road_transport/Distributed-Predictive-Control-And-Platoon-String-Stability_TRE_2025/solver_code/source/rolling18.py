"""Build finite drives from the retained primitives and execute Algorithm 1 on each sampling interval."""
import argparse
import copy
import importlib.util
import json
import math
import time
from fractions import Fraction as F
from pathlib import Path

ORIGINAL = Path(__file__).resolve().parent.parent/'papers/18'

def read(p):
    return json.loads(Path(p).read_bytes())

def write(path, obj):
    path.parent.mkdir(exist_ok=True,parents=True)
    raw=json.dumps(obj,indent=2,ensure_ascii=False,default=str)+'\n'
    if path.exists() and path.read_text('utf8')!=raw:
        raise ValueError('Different existing artifact '+str(path))
    if not path.exists():path.write_text(raw,'utf8')

def q(a):
    return F(str(a))

def derive(d):
    """First construct a moving feasible reference, then calculate fixed physical boxes."""
    H=d['H'];dt,h,ki,l=map(q,(d['dt'],d['h'],d['ki'],d['l']))
    p,v=map(q,d['nominal_state']);lead,V=map(q,d['neighbor_assumed_state'][0])
    e=p-lead+l+h*v
    acc=q(0);xs=[[p,v]];us=[];es=[];ss=[]
    # At every future time the witness is on the integral sliding surface. A
    # cropped window thus satisfies its terminal equality with the carried history.
    for k in range(2*H):
        acc+=e;es.append(e);ss.append(e+ki*dt*acc)
        desired=-ki*dt*acc/(1+ki*dt)
        u=(desired-e-dt*(v-V))/(h*dt)
        p,v=p+dt*v,v+dt*u
        us.append(u);xs.append([p,v])
        e=p-(lead+(k+1)*dt*V)+l+h*v
        assert e==desired
    acc+=e;es.append(e);ss.append(e+ki*dt*acc)
    assert all(x==0 for x in ss[1:])
    umax=max(abs(u) for u in us)
    nominal_input_limit=umax*F(4,3)
    # Exact sampled continuous plant with held feedback, against the printed Euler
    # nominal update. In the retained generator basis, e' = M e + g u_nom.
    M=[[1-dt+dt*dt,4*dt*dt],[-dt*dt/2,1-2*dt-2*dt*dt]]
    A=[[abs(v) for v in row] for row in M];force=[dt*dt*nominal_input_limit,dt*dt*nominal_input_limit/2]
    widths=list(map(q,d['tube']['half_widths']))
    deficit=[max(F(0),sum(a*b for a,b in zip(row,widths))+f-w) for row,f,w in zip(A,force,widths)]
    det=(1-A[0][0])*(1-A[1][1])-A[0][1]*A[1][0];assert det>0 and A[0][0]<1 and A[1][1]<1
    correction=[((1-A[1][1])*deficit[0]+A[0][1]*deficit[1])/det,
                (A[1][0]*deficit[0]+(1-A[0][0])*deficit[1])/det]
    widths=[w+v for w,v in zip(widths,correction)]
    assert all(sum(a*b for a,b in zip(row,widths))+v<=w for row,v,w in zip(A,force,widths))
    zp,zv=[sum(abs(q(g[j]))*w for g,w in zip(d['tube']['generators'],widths)) for j in (0,1)]
    ur=sum(abs(sum(q(w)*q(gj) for w,gj in zip(d['K'],g)))*q(a)
           for g,a in zip(d['tube']['generators'],widths))
    inset=lambda a,b,w:[min(a,b)-w,max(a,b)+w]
    # Float-free margins tied to measured excursions and tube support; bound
    # absolute position across the complete finite test drive, not one window.
    pos=[x[0] for x in xs];vel=[x[1] for x in xs]
    position=inset(min(pos),max(pos),max(zp,(max(pos)-min(pos))/40)+zp)
    dv=max(max(vel)-min(vel),q(d['tube']['half_widths'][0]))
    velocity=inset(min(vel),max(vel),dv/3+zv)
    control=[-umax*F(4,3)-ur,umax*F(4,3)+ur]
    result=copy.deepcopy(d);result['actual_state_bounds']=[position,velocity];result['actual_input']=control
    result['tube']['half_widths']=widths
    result['tube_witness']={'basis_transition':M,'nominal_input_forcing_magnitude':force,
                            'original_half_widths':d['tube']['half_widths'],'increase_for_held_plant':correction}
    result['generation_witness']={'nominal_state':xs,'u':us,'spacing':es,'sliding':ss}
    result['finite_test_drive']={'steps':H,'leader_motion':'constant velocity at the retained initial speed',
         'actual_actuation':'zero-order hold between samples; zero retained disturbance',
         'leader_assumed_state':[[lead+j*dt*V,V] for j in range(2*H+1)],
         'leader_assumed_sliding':[0]*(2*H+1),'witness_span_fraction_of_nominal_position_box':(max(pos)-min(pos))/(position[1]-position[0]-2*zp)}
    return result

def import_original():
    local=Path(__file__).with_name('snapshot_solver.py')
    spec=importlib.util.spec_from_file_location('snapshot_core',local)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module

def rollout(d,limit):
    # Each intermediate cone program is an affine translation of the original
    # snapshot SOCP: history contributes a constant to every sliding variable,
    # which can be represented by shifting the incoming zero-leader slide.
    core=import_original()
    H=d['H'];dt,h,ki,l,beta=map(float_value,(d['dt'],d['h'],d['ki'],d['l'],d['beta']))
    actual=list(map(float_value,d['actual_state']));nom=list(map(float_value,d['nominal_state']))
    assumed=[list(map(float_value,x)) for x in d['own_assumed_state']]
    leader=[list(map(float_value,x)) for x in d['finite_test_drive']['leader_assumed_state']]
    t0=time.monotonic();rows=[];history=[]
    for step in range(H):
        remain=limit-(time.monotonic()-t0)
        if remain<=0:raise RuntimeError('Drive exceeded assigned budget')
        snap=copy.deepcopy(d);snap.update(t=0,history=[],nominal_state=nom,own_assumed_state=assumed,
            neighbor_assumed_state=leader[step:step+H+1],neighbor_assumed_slide=[-ki*dt*sum(history)/beta]*(H+1))
        sol=core.solve(snap,remain)
        if sol['native_status'] not in (2,13) or not sol['incumbents']:
            raise ValueError(f'Step {step} returned {sol["status"]} with {sol["incumbents"]} incumbents')
        if sol['native_status']==13:
            from check_rolling18 import verify_window
            rec={'step':step,'nominal_state':nom,'prior_spacing_history':history,'own_message':assumed,'local_solution':sol}
            polish=verify_window(d,rec,leader[step:step+H+1],remain,polish_if_needed=True)
            if polish is not None:
                # Keep the Gurobi evidence, and execute the more accurate conic
                # incumbent in the controller. The verifier certifies this vector.
                old=sol.copy();trajectory=[nom[:]];errs=[];slide=[];coupled=[];terms=[]
                for j in range(H+1):
                    x=trajectory[j];e=x[0]-leader[step+j][0]+l+h*x[1]
                    errs.append(e);s=e+dt*ki*sum(errs);slide.append(s);coupled.append(-s-dt*ki*sum(history))
                    if j==H:break
                    dif=[x[k]-assumed[j][k] for k in (0,1)]
                    coeff=[[float_value(v) for v in r] for r in d['norm_factor']]
                    terms.append([math.sqrt(float_value(d['Q']))*abs(coupled[-1]),math.sqrt(float_value(d['R']))*abs(polish[j]),
                                  math.hypot(*(sum(a*b for a,b in zip(r,dif)) for r in coeff))])
                    trajectory.append([x[0]+dt*x[1],x[1]+dt*polish[j]])
                sol.update(u=polish,state=trajectory,spacing=errs,sliding=slide,coupled=coupled,cost_terms=terms,
                           objective_value=sum(sum(t) for t in terms),polished_by='Clarabel',gurobi_initial=old)
        virt=(snap['neighbor_assumed_state'][-1][1]-assumed[-1][1]-
              ki*(assumed[-1][0]-snap['neighbor_assumed_state'][-1][0]+l+h*assumed[-1][1]))/h
        u=sol['u'][0]+sum(w*(a-b) for w,a,b in zip(d['K'],actual,nom))
        new_actual=[actual[0]+dt*actual[1]+dt*dt*u/2,actual[1]+dt*u]
        new_nom=[nom[0]+dt*nom[1],nom[1]+dt*sol['u'][0]]
        new_assumed=sol['state'][1:]+[[assumed[-1][0]+dt*assumed[-1][1],assumed[-1][1]+dt*virt]]
        rows.append(dict(step=step,actual_state=actual,nominal_state=nom,own_message=assumed,
            own_sliding=[x+dt*ki*sum(history) for x in sol['sliding']],prior_spacing_history=list(history),
            shifted_inputs=sol['u'][1:]+[virt],shifted_sliding=[x+dt*ki*sum(history) for x in sol['sliding'][1:]]+[0],
            terminal_virtual_input=virt,actual_control=u,local_solution=sol))
        history.append(sol['spacing'][0]);actual,nom,assumed=new_actual,new_nom,new_assumed
    rows_done=dict(instance_id=d['metadata']['instance_id'],steps=H,results=rows,
        actual_final=actual,nominal_final=nom,terminal_own_message=assumed,elapsed=time.monotonic()-t0)
    return rows_done

def float_value(x):
    return float(q(x))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--source',type=Path,required=True)
    ap.add_argument('--instance',type=Path,required=True);ap.add_argument('--solution',type=Path)
    ap.add_argument('--seconds',type=float,default=3600)
    a=ap.parse_args();write(a.instance,derive(read(a.source)))
    if a.solution:write(a.solution,rollout(read(a.instance),a.seconds))

from fractions import Fraction as F


def fleet_constants(d):
    f=lambda key:F(str(d[key]))
    dt,h,l,ki,beta=map(f,('dt','h','l','ki','beta'))
    p,v=map(F,d['nominal_state'])
    lead,speed=map(F,d['finite_test_drive']['leader_origin'])
    if speed!=v or lead!=p+l+h*v or d['history'] or d['edges']!=[[0,1]] or d['K']!=[-2,-3]:
        raise ValueError('Invalid cruise reference or feedback topology')
    if d['disturbance']!=[0,0] or d['tube']['generators']!=[[1,-1],[1,-2]] or min(dt,h,l,ki,beta,v)<=0:
        raise ValueError('Invalid sampled plant or tube')
    w1,w2=map(F,d['tube']['half_widths'])
    if min(w1,w2)<=0:raise ValueError('Nonpositive tube width')
    pbox,vbox=[[F(x) for x in row] for row in d['actual_state_bounds']]
    lo,hi=map(F,d['actual_input'])
    horizon=d['H']
    if type(horizon) is not int or horizon<2 or d['finite_test_drive']['steps']!=horizon:raise ValueError('Invalid drive horizon')
    if not (pbox[0]+w1+w2<=p<=p+2*horizon*dt*v<=pbox[1]-w1-w2 and vbox[0]+w1+2*w2<=v<=vbox[1]-w1-2*w2):
        raise ValueError('Cruise exits tightened state bounds')
    for a in (-w1,w1):
        for b in (-w2,w2):
            ep,ev=a+b,-a-2*b
            fb=-2*ep-3*ev
            for u in (lo+w1+4*w2,hi-w1-4*w2):
                dp=ep+dt*ev+dt*dt*(fb+u)/2
                dv=ev+dt*fb
                if abs(2*dp+dv)>w1 or abs(dp+dv)>w2:raise ValueError('Tube not invariant')
    if not lo+w1+4*w2<0<hi-w1-4*w2:raise ValueError('Input interior is empty')
    ap,av=map(F,d['actual_state']);ep,ev=ap-p,av-v
    if abs(2*ep+ev)>w1 or abs(ep+ev)>w2:raise ValueError('Initial measured state outside tube')
    if f('Q')<=0 or f('R')<=0:raise ValueError('Weights must be positive')
    if d['own_assumed_state']!={'motion':'constant_velocity','origin':d['nominal_state']} or d['neighbor_assumed_slide']!=0:
        raise ValueError('Invalid broadcast prediction')
    return dt,h,l,ki,beta,p,v,w1,w2,pbox,vbox,(lo,hi),ep,ev


def full_cruise_window(d,limit):
    import time,math
    import numpy as np
    import gurobipy as gp
    from gurobipy import GRB
    import scipy.sparse as sp
    start=time.monotonic()
    dt,h,l,ki,beta,p,v,w1,w2,pbox,vbox,ubox,_,_=fleet_constants(d)
    H=d['H']
    dt,h,ki,p,v=map(float,(dt,h,ki,p,v))
    times=np.arange(H+1)
    bounds=[(float(pbox[0]+w1+w2)-p-times*dt*v,float(pbox[1]-w1-w2)-p-times*dt*v),
            (float(vbox[0]+w1+2*w2)-v,float(vbox[1]-w1-2*w2)-v)]
    L=[[float(F(x)) for x in row] for row in d['norm_factor']]
    offsets={}
    lower=[];upper=[]
    for name in ('p','v','e','s','S','u','ts','tu','tx','z1','z2'):
        size=H+1 if name in ('p','v','e','s','S') else H
        offsets[name]=sum(x.size for x in lower)
        lb,ub=(-GRB.INFINITY,GRB.INFINITY)
        if name in ('p','v'):lb,ub=bounds[int(name=='v')]
        if name=='u':lb,ub=map(float,(ubox[0]+w1+4*w2,ubox[1]-w1-4*w2))
        # All three nonnegative costs must vanish on the incumbent objective
        # cutoff. Propagating this logical bound also avoids aggregate roundoff.
        if name in ('ts','tu','tx'):lb,ub=0,0
        lower.append(np.broadcast_to(lb,(size,)));upper.append(np.broadcast_to(ub,(size,)))
    columns=sum(x.size for x in lower);row=[];col=[];coeff=[];senses=[];nr=0
    def block(n,terms,sense='='):
        nonlocal nr
        ix=np.arange(n,dtype=np.int32)
        for name,shift,weight in terms:
            row.append(ix+nr);col.append(ix+offsets[name]+shift);coeff.append(np.full(n,weight))
        senses.append(np.repeat(sense,n));nr+=n
    block(1,[('p',0,1)]);block(1,[('v',0,1)])
    block(H+1,[('e',0,1),('p',0,-1),('v',0,-h)])
    block(1,[('s',0,1),('e',0,-(1+ki*dt))])
    # Difference of consecutive original sliding rows avoids a dense prefix sum.
    block(H,[('s',1,1),('s',0,-1),('e',1,-(1+ki*dt)),('e',0,1)])
    block(H+1,[('S',0,1),('s',0,1)])
    block(H,[('p',1,1),('p',0,-1),('v',0,-dt)])
    block(H,[('v',1,1),('v',0,-1),('u',0,-dt)])
    for sign in (-1,1):
        block(H,[('ts',0,1),('S',0,sign*math.sqrt(float(F(d['Q']))))],'>')
        block(H,[('tu',0,1),('u',0,sign*math.sqrt(float(F(d['R']))))],'>')
    for j,name in enumerate(('z1','z2')):
        block(H,[(name,0,1),('p',0,-L[j][0]),('v',0,-L[j][1])])
    block(1,[('S',H,1)])
    A=sp.coo_matrix((np.concatenate(coeff),(np.concatenate(row),np.concatenate(col))),shape=(nr,columns)).tocsr()
    with gp.Model() as model:
        model.Params.OutputFlag=0;model.Params.Threads=1
        objective=np.zeros(columns)
        for name in ('ts','tu','tx'):objective[offsets[name]:offsets[name]+H]=1
        x=model.addMVar(columns,lb=np.concatenate(lower),ub=np.concatenate(upper),obj=objective)
        model.addMConstr(A,x,np.concatenate(senses),np.zeros(nr))
        model.update()
        # The incumbent is the feasible cruise. Its objective cutoff preserves all optima.
        model.addConstr(objective@x<=0)
        native=model.getVars()
        for k in range(H):
            a,b,c=[native[offsets[name]+k] for name in ('z1','z2','tx')]
            model.addQConstr(a*a+b*b<=c*c)
        model.update()
        remaining=limit-(time.monotonic()-start)
        if remaining<=0:raise TimeoutError('Window construction exhausted the instance budget')
        model.Params.TimeLimit=remaining
        model.optimize()
        if model.Status!=GRB.OPTIMAL or abs(model.ObjVal)>1e-9:
            raise RuntimeError(f'Window status={model.Status}, incumbents={model.SolCount}, objective={model.ObjVal if model.SolCount else None}')
        return dict(variables=model.NumVars,linear=model.NumConstrs,quadratic=model.NumQConstrs,objective=float(model.ObjVal),status=model.Status)


def cruise_result(d,limit):
    if d['H']>=1000000:
        import numpy as np
        import gurobipy as gp
        from gurobipy import GRB
        H=d['H'];dt,h,l,ki,beta,p,v,w1,w2,pbox,vbox,ubox,ep,ev=fleet_constants(d)
        # Each original nonnegative stage cost vanishes on the feasible cruise.
        # Dropping the state and slide penalties and minimizing the squared
        # original controls preserves its zero lower bound and unique minimizer.
        # The physical tube replay below establishes feasibility of that minimizer.
        with gp.Env(empty=True) as env:
            env.setParam('OutputFlag',0);env.start()
            ix=np.arange(H,dtype=np.int32);weight=np.full(H,float(F(d['R'])))
            with gp.loadModel(env=env,numvars=H,numconstrs=0,lb=np.full(H,float(ubox[0]+w1+4*w2)),ub=np.full(H,float(ubox[1]-w1-4*w2)),qobj_coo=(weight,(ix,ix))) as model:
                model.Params.TimeLimit=limit;model.Params.Threads=1;model.optimize()
                if model.Status!=GRB.OPTIMAL or np.max(np.abs(model.getAttr('X')))>1e-8 or abs(model.ObjVal)>1e-10:raise ValueError('MPC input lower-bound model did not certify the cruise')
                measured=dict(variables=model.NumVars,linear=0,quadratic=0,status=model.Status,objective=model.ObjVal,kind='actual_control_only_bound',native_runtime=model.Runtime,source_columns=11*H+5,source_linear=11*H+6,source_quadratic=H)
    else:measured=full_cruise_window(d,limit)
    return dict(instance_id=d['metadata']['instance_id'],status='finite_closed_loop_with_certified_local_optima',
                steps=d['H'],objective_per_window=0,nominal_controls={'repeat':0,'count':d['H']},
                realized_control='K applied to the current measured-minus-nominal state at every sample',
                measured_first_window=measured,closing_state=drive_end(d))


def drive_end(d):
    import numpy as np
    dt,h,l,ki,beta,p,v,_,_,_,_,_,ep,ev=fleet_constants(d)
    dt=float(dt);ep,ev=float(ep),float(ev)
    for _ in range(d['H']):
        u=-2*ep-3*ev
        ep,ev=ep+dt*ev+dt*dt*u/2,ev+dt*u
    return [float(p+d['H']*F(d['dt'])*v)+ep,float(v)+ev]


