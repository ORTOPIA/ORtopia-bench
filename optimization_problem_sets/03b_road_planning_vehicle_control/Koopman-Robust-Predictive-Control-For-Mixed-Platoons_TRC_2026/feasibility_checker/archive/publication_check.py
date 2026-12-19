"""Check a submitted policy or certificate using this problem's mathematical verifier."""
import importlib.util
import json
from pathlib import Path

def platoon_parameters(case):
    from fractions import Fraction as Rat
    n=case['n'];d=2*n;N=case['N'];L=case['hankel_depth'];T=case['T'];m=d+1
    if not (n>=2 and N==2 and L==3 and T>=4*d+1+4*L and case['S']==N*(d+1) and case['n_z']==m):raise ValueError('inconsistent dimensions')
    expected={'encoding':'signed_vehicle_component_pulses','state_times_per_coordinate':[1,3],'coordinate_stride':4,'state_amplitudes':[1,-1],'control_initial_times':[0,2],'control_initial_values':[1,-1],'distinct_channel_end_pulses':[4*d+j*L for j in (1,2,3)]}
    if case['offline']!=expected or case['encoder']['family']!='absolute_first_spacing' or abs(case['encoder']['orientation'])!=1 or case['encoder']['relu_bias']<=0:raise ValueError('offline signal or lifted encoder outside the registered model')
    meas=case['measurement'];ref=case['reference'];unc=case['uncertainty'];lim=case['limits'];w=case['weights']
    if any(meas[k] for k in ('other_deviations','disturbance')) or ref['other_components'] or w['xi']!=1:raise ValueError('unsupported initial state, reference or decay')
    if any(unc[k]!=1 for k in ('physical_predictor_radius','physical_projection_radius','physical_process_radius')):raise ValueError('uncertainty coefficients')
    g=unc['latent_radius']+d-1;delta=g+1;c=1+unc['epsilon_max']+unc['vartheta_max'];a=c+sum(map(abs,meas['first_state_pair']));M=lim['input_magnitude'];q=w['rho_s'];rv=w['rho_v'];R=w['R'];target=abs(ref['first_spacing']);sign=1 if ref['first_spacing']>0 else -1;k=Rat(2,3)
    if min(q,rv,R,M,c,unc['epsilon_max'],unc['vartheta_max'])<=0 or unc['latent_radius']<2:raise ValueError('nonpositive model parameter')
    w0=delta*a+1;loss=target-w0;L0=delta+k;t=q*loss*L0/(R+q*L0**2)
    if not (0<t<M and loss>L0*t and delta*(c+g*a)+1>target and lim['velocity_deviation']>=delta*(c+g*(a+M)+M)+1 and lim['spacing_deviation']>=target+lim['velocity_deviation']+k*M):raise ValueError('declared fleet limits or active tracking regime differ')
    return dict(d=d,g=g,delta=delta,c=c,a=a,M=M,q=q,rv=rv,R=R,target=target,sign=sign,k=k,loss=loss,L0=L0,t=t,ds=lim['spacing_deviation'],dv=lim['velocity_deviation'],T=T)


def check_platoon(case,submission):
    from fractions import Fraction as Q
    if 'instance_id' in submission and submission['instance_id']!=case['instance_id']:raise ValueError('incorrect instance')
    p=platoon_parameters(case);d=p['d'];var=submission.get('variables',submission);u=list(map(Q,var['u']));states=var['x'];assert len(u)==len(states)==2 and max(map(abs,u))<=p['M']
    previous=sum(abs(Q(v)) for v in case['measurement']['first_state_pair']);cost=Q(0)
    for stage,(control,vector) in enumerate(zip(u,states)):
        if isinstance(vector,list):
            if len(vector)!=d:raise ValueError('incomplete stage')
            default=Q(0);values={j:Q(v) for j,v in enumerate(vector) if Q(v)}
        else:
            if vector['size']!=d:raise ValueError('wrong stage dimension')
            default=Q(vector['default']);values={int(j):Q(v) for j,v in vector['exceptions'].items()}
            if len(values)!=len(vector['exceptions']) or any(j<0 or j>=d for j in values):raise ValueError('invalid sparse state coordinate')
        first=values.pop(0,default);a=p['c']+previous+abs(control);previous=p['g']*a;width=a+previous+1;center=p['k']*control;target=p['sign']*p['target']
        if not (target-p['ds']<=center-width and center+width<=target+p['ds'] and width<=min(p['ds'],p['dv']) and center-width<=first<=center+width):raise ValueError('source containment or first state membership')
        if len(values)<d-1 and abs(default)>width or any(abs(v)>width for v in values.values()):raise ValueError('other vehicle state membership')
        cost+=p['q']*(first-target)**2+p['R']*control**2+((d//2-1)*p['q']+(d//2)*p['rv'])*default**2+sum((p['rv'] if j%2 else p['q'])*(x*x-default**2) for j,x in values.items())
    # For either control orientation the first-stage distance is at least
    # max(0,loss-L0*abs(u0)); all remaining tracking costs are nonnegative.
    t=p['t'];lower=p['R']*t*t+p['q']*(p['loss']-p['L0']*t)**2
    if 'objective_exact' in submission and Q(submission['objective_exact'])!=cost:raise ValueError('incorrect exact objective')
    if 'objective_value' in submission and abs(float(submission['objective_value'])-float(cost))>1e-8*max(1,float(cost)):raise ValueError('incorrect objective')
    if submission.get('status')=='OPTIMAL' and cost!=lower:raise ValueError('positive objective gap')
    if 'historical_whole_U_variant' in submission:
        hist=submission['historical_whole_U_variant'];wanted=min(p['target'],p['delta']*(p['a']+p['M'])+1+p['k']*p['M'])
        if list(map(Q,hist['u']))!=[0,0] or Q(hist['first_state'])!=p['sign']*wanted or Q(hist['second_state'])!=p['sign']*p['target'] or hist['other_states']!=0:raise ValueError('incorrect full-input reachable-box variant')
    return {'passed':True,'objective_exact':str(cost),'source_global_lower_bound':str(lower),'original_physical_rows_with_input_bounds':8*d+4}


def check(instance_path, solution_path):
    case=json.loads(Path(instance_path).read_bytes());submission=json.loads(solution_path.read_bytes())
    if case.get('layout')=='excited_koopman_platoon':return check_platoon(case,submission)
    spec = importlib.util.spec_from_file_location("_P0480_verification", Path(__file__).with_name("verify_solution.py"))
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    return verifier.verify_documents(instance_path, solution_path)
