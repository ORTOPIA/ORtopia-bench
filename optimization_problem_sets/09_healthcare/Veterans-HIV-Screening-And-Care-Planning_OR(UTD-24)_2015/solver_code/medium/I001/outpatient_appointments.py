from __future__ import annotations
"""Coupled outpatient booking refinement of a single aggregate health-service system."""
import base64
import math
import time
import zlib
import numpy as np


def packed(x):
    v=np.ascontiguousarray(x,dtype='<f8')
    return dict(encoding='f64le_zlib_base64',shape=list(v.shape),data=base64.b64encode(zlib.compress(v.tobytes(),6)).decode())


def unpacked(obj,shape):
    if isinstance(obj,dict):
        if obj.get('encoding')!='f64le_zlib_base64' or obj.get('shape')!=list(shape):raise ValueError('Wrong array encoding or shape')
        decoder=zlib.decompressobj();v=decoder.decompress(base64.b64decode(obj['data'],validate=True),8*math.prod(shape)+1)
        if not decoder.eof or decoder.unused_data:raise ValueError('Malformed compressed numeric array')
        a=np.frombuffer(v,dtype='<f8').reshape(shape)
    else:a=np.asarray(obj,dtype=float)
    if a.shape!=shape or not np.isfinite(a).all():raise ValueError('Incomplete or nonfinite appointment submission')
    return a


def add_service(d,n,seed):
    if n%2 or n<2:raise ValueError('Choose an even number of enrolled patient panels in each risk group')
    T=12*d['T'];rng=np.random.default_rng(seed)
    members=np.asarray(d['initial']['U']).sum(0);rates=np.asarray([rng.multinomial(int(round(x))-n,np.full(n,1/n))+1 for x in members])
    hours=['%02d-%02d'%(day,hour) for day in range(1,22) for hour in range(9,17)]
    slots=np.asarray(rng.uniform(.88,1.12,(T,len(hours))));slots/=slots.sum(1,keepdims=True)
    roster=dict(enrolled_beneficiaries=rates.tolist(),primary_care_hour_ids=hours,staffed_hour_shares=slots.tolist(),
                preferred_hour=rng.integers(0,len(hours),size=(2,n)).tolist(),
                original_primary_care_load='screened outpatient visits V[i,r,t], i < 7, plus required outpatient visits U[i,r,t], 7 <= i < 13',
                availability='At each session a panel may reserve at most the staffed share times 1.3 + 0.2*(1+cos(2*pi*(session-preference)/168)). Appointment shares across all sessions sum to one.')
    d.update(appointment_roster_encoding='enrolled_primary_care_panels_v1',model_variant='coupled_extension',
             original_dimensions=dict(risk_groups=2,health_classes=14,years=d['T'],months=T,original_service_centers=['P','L','S'],original_actions='monthly screening, test-result delivery, entry to care, and workforce'),
             coupling='The original clinic patient flow determines monthly referrals for both risk groups. All enrolled panels book into the same primary-care staff and session capacities, charged to the original annual budgets.',appointment_roster=roster)


def geometry(d):
    a=d['appointment_roster'];members=np.asarray(a['enrolled_beneficiaries'],dtype=float);weights=members/members.sum(1,keepdims=True)
    H=12*d['T'];slot=np.asarray(a['staffed_hour_shares'],dtype=float);pref=np.asarray(a['preferred_hour'],dtype=float);J=len(a['primary_care_hour_ids'])
    if members.ndim!=2 or members.shape[0]!=2 or min(members.ravel())<1 or not np.equal(np.floor(members),members).all() or slot.shape!=(H,J) or not np.isfinite(slot).all() or np.min(slot)<=0 or np.max(abs(slot.sum(1)-1))>1e-12 or len(set(a['primary_care_hour_ids']))!=J or pref.shape!=members.shape:raise ValueError('Invalid patient panel or staffed hour roster')
    quality=np.cos(2*np.pi*(np.arange(J)-pref[:,:,None])/J)
    return weights,slot,quality


def count(d):
    weights,slot,_=geometry(d);g=np.asarray(d['theta_untreat']);patients=np.asarray(d['initial']['U'])
    gamma=d['alpha']*d['beta']
    if not (0<=gamma<1 and (patients[7:13].sum(0)>0).all()):raise ValueError('The initial assessed referral volume must be positive')
    for r in range(2):
        if not any(patients[i,r]>0 and g[r,i,i]>0 and g[r,i,7:13].sum()>0 for i in range(7)):raise ValueError('Some future risk/month may lack actual patients')
    return len(slot)*2*(weights.shape[1]//2)*(slot.shape[1]//2)


def clinical_capacity(d,core,clinic,values):
    m,state,control,screen,staff,P=clinic.patient_backbone(d,core)
    try:
        bins=d['M_part']*len(control['V']);names=m.getAttr('VarName');prefix=len(names)
        a=unpacked(values,(prefix+bins,));H=12*d['T'];loads=np.zeros((H,2))
        for t in range(H):
            for r in range(2):
                loads[t,r]=sum(a[control['V'][i,r,t].index] for i in range(7))+sum(a[state['U'][i,r,t].index] for i in range(7,13))
        cap=min(d['A']['P'][w]/d['y']['P'][w]*a[staff[w,'P'].index]+math.log1p(-d['service_alpha']['P'])/d['service_tau']['P'] for w in d['workers_at']['P'])
        return a,loads,cap
    finally:m.dispose()


def check(d,sol,core,clinic):
    try:
        z=sol['decision_values'];w,slots,quality=geometry(d);H,J=slots.shape;R,P=w.shape
        if z['encoding']!='primary_care_booking_v1':raise ValueError('Unknown appointment submission')
        vals,loads,cap=clinical_capacity(d,core,clinic,z['clinical_values'])
        payload={'decision_values':vals}
        if 'objective_value' in sol:payload['objective_value']=sol['objective_value']
        clinical=clinic.check_submission(d,payload,core)
        if not clinical['passed']:raise ValueError('Original patient flow, budget, or workforce restrictions failed: '+str(clinical))
        plan=unpacked(z['booking_probabilities'],(H,R,P,J));wc=0.;preference=0.
        for t in range(H):
            a=plan[t];q=loads[t,:,None]*w;assigned=(q[:,:,None]*a).sum((0,1));bound=slots[t]*cap
            wc=max(wc,float(-a.min()),float(np.max(a-slots[t]*(1.5+.2*quality))),float(np.max(abs(a.sum(2)-1))),float(np.max(assigned-bound)))
            preference+=float((q[:,:,None]*a*quality).sum())
        return dict(passed=bool(wc<=1e-6),maximum_booking_violation=wc,source_clinical_replay=clinical,preference_score=preference,
                    minimum_actual_monthly_referrals=float(loads.min()),physical_booking_policies=plan.size,certified_independent_exchange_directions=count(d))
    except (KeyError,IndexError,TypeError,ValueError,OverflowError,zlib.error) as exc:return dict(passed=False,violation=str(exc))


def allocate(d,native,core,clinic,limit):
    begin=time.monotonic();w,slots,quality=geometry(d);H,J=slots.shape;R,P=w.shape
    raw=np.asarray(native['values']);vals,loads,cap=clinical_capacity(d,core,clinic,raw)
    if min(loads.ravel())<=0:raise ValueError('An appointment risk/month has zero visits')
    # Each disjoint 2-by-2 exchange preserves both panel totals and the hourly
    # staff load. Positive booking headroom at all four cells permits each
    # exchange independently in both directions. Normalize the exchanges in
    # units of the original session probability for stable LP scaling.
    j0=slots[:,None,None,::2];j1=slots[:,None,None,1::2];a0=w[None,:,::2,None];a1=w[None,:,1::2,None];ratio=a0/a1
    unit=np.minimum(j0,j1)*np.minimum(1,1/ratio);coef=quality[:,::2,::2]-quality[:,::2,1::2]-quality[:,1::2,::2]+quality[:,1::2,1::2]
    def slack(p,j):return .5+.2*quality[None,:,p::2,j::2]
    shape=(H,R,P//2,J//2)
    upper=np.minimum.reduce(np.broadcast_arrays(slack(0,0)*j0,j1,j0/ratio,slack(1,1)*j1/ratio))/unit
    lower=-np.minimum.reduce(np.broadcast_arrays(j0,slack(0,1)*j1,slack(1,0)*j0/ratio,j1/ratio))/unit
    # Each normalized exchange is independent and only changes appointment
    # preference. The zero exchange is feasible for every clinical policy.
    coefficient=coef[None,:,:,:]*unit*loads[:,:,None,None]*a0
    delta=np.where(coefficient>0,upper,np.where(coefficient<0,lower,0.))*unit
    sec=time.monotonic()-begin
    loaded=dict(variables=math.prod(shape),constraints=math.prod(shape))
    plan=np.broadcast_to(slots[:,None,None,:],(H,R,P,J)).copy()
    plan[:,:,::2,::2]+=delta;plan[:,:,::2,1::2]-=delta;plan[:,:,1::2,::2]-=ratio*delta;plan[:,:,1::2,1::2]+=ratio*delta
    cm=native['solver_metadata'];src=dict(variables=cm['original_variables']+plan.size,constraints=cm['original_constraints']+plan.size+H*R*P+H*J*len(d['workers_at']['P']))
    sol=dict(status=native['status'],objective_value=native['objective_value'],best_bound=native['best_bound'],certified_relative_gap=native['certified_relative_gap'],
             native_seconds=native['native_seconds'],native_status=native['native_status'],
             decision_values=dict(encoding='primary_care_booking_v1',clinical_values=packed(vals),booking_probabilities=packed(plan)),
             solver_metadata=dict(actual_counts=cm['actual_counts'],source_model=src,clinical_optimizer=cm['actual_counts'],booking_optimizer=loaded,
                 booking_optimizer_method='Exact independent box-constrained linear appointment exchanges',booking_elapsed_seconds=sec,
                 full_model_optimality_proven=cm['full_model_optimality_proven'],native_time_limit_seconds=cm['native_time_limit_seconds'],
                 native_termination_reason=cm['native_termination_reason'],clinical_solve_wall_seconds=cm['solve_wall_seconds'],
                 native_started_monotonic=cm['native_started_monotonic'],native_returned_monotonic=cm['native_returned_monotonic'],minimum_monthly_referrals=float(np.min(loads)),original_dimensions=d['original_dimensions'],model_variant='coupled_extension'))
    sol['validation']=check(d,sol,core,clinic)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
