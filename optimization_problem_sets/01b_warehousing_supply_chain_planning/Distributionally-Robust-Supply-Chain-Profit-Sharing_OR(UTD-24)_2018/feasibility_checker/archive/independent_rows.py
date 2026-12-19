"""Independent lifted-contract residuals and nonnegative bounds."""

import math,json

from decimal import Decimal

from fractions import Fraction as F

NAMES = ('s','A','U','x','q0','t0','z0','y0','g0','alpha','q','p','r','v','t','z','y','u')

NONNEG = {'s','A','t0','z0','y0','g0','t','z','y','u'}

TOL = 2e-12

class Invalid(ValueError):
    pass

def need(ok, message):
    if not ok:
        raise Invalid(message)

def num(x):
    need(not isinstance(x, bool) and isinstance(x, (int, float, Decimal, F)), 'Expected a finite number, not a boolean or string')
    if isinstance(x, float):
        need(math.isfinite(x), 'Nonfinite number')
    if isinstance(x, Decimal):
        need(x.is_finite(), 'Nonfinite decimal')
    return x if isinstance(x, F) else F(str(x))

def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, 'Duplicate JSON key: ' + key)
        result[key] = value
    return result

def bad_constant(token):
    raise Invalid('Nonfinite JSON token: ' + token)

def load_bytes(raw):
    return json.loads(raw.decode('utf-8-sig'), parse_float=Decimal, parse_constant=bad_constant, object_pairs_hook=unique)

def finite(x):
    value = float(x)
    need(math.isfinite(value), 'Nonfinite report measurement')
    return value

def rows(c, v, binary64=False):
    cv = float if binary64 else (lambda x:x)
    m,mu,b,d = [cv(c[z]) for z in ('m','mu','beta','d')]
    s,A,U,x,q0,t0,z0,y0,g0,a,q,p,r,value,t,z,y,u = [v[n] for n in NAMES]
    return [
        ('R1_sigma_squared','Q','==',s*s,cv(c['variance'])),
        ('R1_threshold_radical_squared','Q','==',A*A,cv(c['radical_squared'])),
        ('R1_threshold_eq17','Q','==',cv(2*c['H'])*U,cv(2*c['m']*c['H']+c['k']*c['mu'])-s*A),
        ('R2_supplier_interval_lower_alpha','L','>=',x,m-U),
        ('R2_supplier_interval_upper_alpha','L','<=',x,d),
        ('R2_response_radical','Q','==',t0*t0+x*x,b),
        ('R2_t0_squared','Q','==',z0,t0*t0),
        ('R2_t0_cubed','Q','==',y0,t0*z0),
        ('R2_capacity_eq18','Q','==',q0*t0,mu*t0+s*x),
        ('R2_scaled_h_prime_eq50','Q','==',g0,q0*y0-b*s*(d-x)),
        ('R2_global_response_complementarity','Q','==',(x-m+U)*g0,0),
        ('eq21_alpha_lower_wu_equals_w0','L','>=',a,x),
        ('eq21_alpha_upper_wl_equals_f','L','<=',a,d),
        ('R3_response_radical','Q','==',t*t+a*a,b),
        ('R3_t_squared','Q','==',z,t*t),
        ('R3_t_cubed','Q','==',y,t*z),
        ('R3_capacity_eq18','Q','==',q*t,mu*t+s*a),
        ('R3_profit_eq16','Q','==',p,mu*a-s*t+cv(c['k']/2)),
        ('R3_positive_fraction_denominator','Q','==',u,q*y),
        ('R3_fraction_eq21_eq22','Q','==',r*u,b*s*(d-a)),
        ('R3_retailer_profit_eq21','Q','==',value,r*p)]

def residuals(c, values):
    need(set(values)==set(NAMES), 'Incomplete full lifted witness')
    v = {k:finite(num(x)) for k,x in values.items()}
    need(max(abs(x) for x in v.values())<=10000, 'Witness magnitude budget exceeded')
    measured, failures = {},[]
    for name,kind,sense,lhs,rhs in rows(c,v,True):
        diff = finite(lhs-rhs)
        norm = diff/max(1.0,abs(lhs),abs(rhs))
        error = abs(norm) if sense=='==' else max(0.0,-norm if sense=='>=' else norm)
        measured[name] = {'kind':kind,'sense':sense,'residual':diff,'normalized_violation':error}
        if error>TOL:
            failures.append(name)
    for name in sorted(NONNEG):
        if v[name]<0:
            failures.append('nonnegative:'+name)
    return {'rows':measured,'nonnegative_bound_values':{n:v[n] for n in sorted(NONNEG)},'maximum_normalized_violation':max(z['normalized_violation'] for z in measured.values()),'failed_rows':failures}
