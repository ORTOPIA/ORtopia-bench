
"""Check every scenario of the current P0001 TeX using bounded-memory reconstruction."""
import numpy as np
from appointments_real import decode, coefficients

def check(spec, result, tolerance=1e-5):
    a = np.asarray(result['solution']['appointments'], dtype=float)
    p,n,o = (spec['parameters'][k] for k in ('patients','stations','scenarios'))
    T = float(spec['parameters']['day_minutes'])
    if a.shape != (p,n) or not np.isfinite(a).all():
        raise ValueError('Complete finite appointment matrix required')
    if a.min() < -tolerance or a.max() > T+tolerance or abs(a[0,0]) > tolerance:
        raise ValueError('26a appointment domain/origin violation')
    if np.any(np.diff(a,axis=0) < -tolerance) or np.any(np.diff(a,axis=1) < -tolerance):
        raise ValueError('24/25 appointment monotonicity violation')
    d = decode(spec)
    if d.shape != (p,n,o) or not np.isfinite(d).all() or np.any(d < 0) or np.any(d != np.floor(d)):
        raise ValueError('Complete integer scenario durations required')
    c = coefficients(p,n)
    M = max(1.,T+float(d.sum(axis=(0,1),dtype=np.float64).max()))
    maxima = {}; total_cost = 0.; scenario_count = 0
    def violation(label, values):
        arr = np.asarray(values,dtype=float)
        if not np.isfinite(arr).all():
            raise ValueError('Nonfinite reconstructed variable/row: '+label)
        v = max(0.,float(arr.max(initial=0.)))
        maxima[label] = max(maxima.get(label,0.),v)
        if v > tolerance:
            raise ValueError('Full-model row failed '+label+': '+str(v))
    for start in range(0,o,4096):
        block = d[:,:,start:start+4096]; count = block.shape[2]
        s = np.empty((p,n,count)); cost=np.zeros(count)
        for i in range(p):
            for j in range(n):
                previous_station = s[i,j-1]+block[i,j-1] if j else np.zeros(count)
                previous_patient = s[i-1,j]+block[i-1,j] if i else np.zeros(count)
                r = np.maximum(a[i,j],previous_station) if j else np.full(count,a[i,j])
                v = np.maximum(a[i,j],previous_patient) if i else np.full(count,a[i,j])
                s[i,j] = np.maximum(r,v)
                violation('11',r-s[i,j]); violation('12',v-s[i,j])
                violation('26a_recoursedomain',-np.minimum(np.minimum(r,v),s[i,j]))
                if j:
                    z = (a[i,j] > previous_station).astype(np.int8)
                    violation('13b',a[i,j]-r); violation('14',previous_station-r)
                    violation('15',r-a[i,j]-M*(1-z)); violation('16',r-previous_station-M*z)
                    gamma_L=r-previous_station; violation('10b_26b',-gamma_L)
                    cost += c['C_L_k'][i]*gamma_L
                else:
                    violation('13a',np.abs(r-a[i,j]))
                if i:
                    y = (a[i,j] > previous_patient).astype(np.int8)
                    violation('18',a[i,j]-v); violation('19',previous_patient-v)
                    violation('20',v-a[i,j]-M*(1-y)); violation('21',v-previous_patient-M*y)
                    gamma_R=v-previous_patient; violation('10d_26b',-gamma_R)
                    cost += c['C_R_n'][j]*gamma_R
                else:
                    violation('17',np.abs(v-a[i,j]))
                gamma_W=s[i,j]-r; gamma_I=s[i,j]-v
                violation('10a_26b',-gamma_W); violation('10c_26b',-gamma_I)
                cost += c['C_W_k'][i]*gamma_W+c['C_I_n'][j]*gamma_I
        f=np.maximum(T,s[-1]+block[-1]); gamma_O=f-T
        violation('22',T-f); violation('23',s[-1]+block[-1]-f)
        violation('10e_26b',-gamma_O)
        cost += (gamma_O*np.asarray(c['C_O_n'])[:,None]).sum(axis=0)
        violation('scenario_cost_domain',-cost)
        total_cost += float(cost.sum()); scenario_count += count
    objective=total_cost/o
    error=abs(objective-float(result['objective_value']))
    if not np.isfinite(error) or error>tolerance*max(1.,abs(objective)):
        raise ValueError('Full-scenario objective mismatch')
    return {'passed':True,'complete_for_current_tex':True,'certificate_type':'full_scenario_reconstruction',
            'scenarios_checked':scenario_count,'service_durations_checked':int(d.size),
            'row_family_max_violations':maxima,'objective_recomputed':objective,'objective_error':error,
            'big_M':M,'binary_domain_certificate':'All y/z explicitly reconstructed by boolean comparisons (0/1); invalid boundary y/z omitted as TeX permits.',
            'representation':'Appointments plus the fixed max-plus decoder define every original recourse variable for every scenario; no scenario sampling.',
            'optimality_claim':False}
