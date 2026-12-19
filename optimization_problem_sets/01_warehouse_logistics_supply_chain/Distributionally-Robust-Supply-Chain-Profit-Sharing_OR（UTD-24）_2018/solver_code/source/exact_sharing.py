"""Exact outer Sturm certificate and inner contact proof for frozen Model M."""
import hashlib
import json
import math
import os
from fractions import Fraction as F
from pathlib import Path
import time


def poly_trim(values):
    values=list(map(F,values))
    while len(values)>1 and not values[-1]:
        values.pop()
    return values


def poly_add(left,right):
    values=[F(0)]*max(len(left),len(right))
    for i,value in enumerate(left):
        values[i]+=value
    for i,value in enumerate(right):
        values[i]+=value
    return poly_trim(values)


def poly_scale(values,factor):
    return poly_trim(value*factor for value in values)


def poly_multiply(left,right):
    values=[F(0)]*(len(left)+len(right)-1)
    for i,a in enumerate(left):
        for j,b in enumerate(right):
            values[i+j]+=a*b
    return poly_trim(values)


def poly_derivative(values):
    return poly_trim([i*value for i,value in enumerate(values) if i] or [0])


def poly_evaluate(values,x):
    result=F(0)
    for value in reversed(values):
        result=result*x+value
    return result


def poly_remainder(dividend,divisor):
    result=dividend[:]
    while any(result) and len(result)>=len(divisor):
        factor=result[-1]/divisor[-1]
        degree=len(result)-len(divisor)
        for j,coefficient in enumerate(divisor,degree):
            result[j]-=factor*coefficient
        result=poly_trim(result)
    return result


def sturm_root_count(polynomial,left,right):
    sequence=[polynomial,poly_derivative(polynomial)]
    while any(sequence[-1]):
        remainder=poly_remainder(sequence[-2],sequence[-1])
        if not any(remainder):
            break
        sequence.append(poly_scale(remainder,-1/abs(remainder[-1])))

    def changes(x):
        signs=[]
        for part in sequence:
            result=poly_evaluate(part,x)
            if result:
                signs.append(result>0)
        return sum(a!=b for a,b in zip(signs,signs[1:]))

    return changes(left)-changes(right)


def exact_sharing(data,native):
    c,validation=native.validate_instance(data)
    I=native.Interval
    sroot=I(c['variance']).sqrt(144)
    Aroot=I(c['radical_squared']).sqrt(144)
    if sroot.lo!=sroot.hi or Aroot.lo!=Aroot.hi:
        raise ValueError('Exact circle parameterization expects the registered rational threshold data')
    s=sroot.lo
    A=Aroot.lo
    m,mu,H,k,B,f,d=(c[key] for key in ('m','mu','H','k','beta','f','d'))
    U=(2*m*H+k*mu-s*A)/(2*H)
    anchor_a=m-U
    anchor_t=(mu*A+k*s)/(2*H)
    if anchor_t<=0 or anchor_a**2+anchor_t**2!=B:
        raise ValueError('The threshold must give a rational point on the positive circle branch')

    def parameter(alpha):
        t=(B-alpha.square()).sqrt(144)
        denominator=B+anchor_a*alpha+anchor_t*t
        if denominator.lo<=0:
            raise ValueError('The original interval crosses the circle parameter cut')
        return (anchor_t*alpha-anchor_a*t)/denominator

    w0=validation['w0_enclosure']
    left_w,right_w=F(w0['lower_exact']),F(w0['upper_exact'])
    lower_a=I(m-right_w,m-left_w)
    lower_z=parameter(lower_a)
    upper_z=parameter(I(d))
    if not lower_z.hi<upper_z.lo:
        raise ValueError('The original complete outer interval cannot be separated')

    # The circle parameter z removes all radicals from outer profit.
    # For a=A(z)/W(z), t=T(z)/W(z), the exact profit is
    # s*beta*(d*W-A)*(mu*A-s*T+k*W/2)*W / ((mu*T+s*A)*T^2).
    W=[F(1),F(0),F(1)]
    Ap=[anchor_a,2*anchor_t,-anchor_a]
    Tp=[anchor_t,-2*anchor_a,-anchor_t]
    Qp=poly_add(poly_scale(Tp,mu),poly_scale(Ap,s))
    Pp=poly_add(poly_add(poly_scale(Ap,mu),poly_scale(Tp,-s)),poly_scale(W,k/2))
    gap=poly_add(poly_scale(W,d),poly_scale(Ap,-1))
    numerator=poly_scale(poly_multiply(poly_multiply(gap,Pp),W),s*B)
    denominator=poly_multiply(poly_multiply(Qp,Tp),Tp)
    polynomial=poly_add(poly_multiply(poly_derivative(numerator),denominator),
                        poly_scale(poly_multiply(numerator,poly_derivative(denominator)),-1))
    if sturm_root_count(polynomial,lower_z.lo,upper_z.hi)!=1:
        raise ValueError('Expected exactly one stationary root on the whole certified outer interval')
    left,right=lower_z.lo,upper_z.hi
    if not poly_evaluate(polynomial,left)>0 or not poly_evaluate(polynomial,right)<0:
        raise ValueError('Sturm root must separate increasing and decreasing outer profit')
    while right-left>F(1,10**32):
        mid=(left+right)/2
        value=poly_evaluate(polynomial,mid)
        if not value:
            left=right=mid
            break
        if value>0:left=mid
        else:right=mid
    root_interval=I(left,right)
    if not lower_z.hi<root_interval.lo<=root_interval.hi<upper_z.lo:
        raise ValueError('Stationary root is not strictly inside the original domain')
    zz=root_interval.square()
    aa=(anchor_a*(1-zz)+2*anchor_t*root_interval)/(1+zz)
    tt=(anchor_t*(1-zz)-2*anchor_a*root_interval)/(1+zz)
    Q=mu+s*aa/tt
    profit=(d-aa)*s*B*(mu*aa-s*tt+k/2)/(Q*tt*tt*tt)

    # The rank-two price support has zero variance in the orthogonal affine
    # residual. Two moments for |D-Q| and two for signed (D-Q) determine the
    # exact Cauchy contact law. Its total mass identity follows from
    # cov(P,D)^2 = Var(P) Var(D) and c^2 E[(D-Q)^2] = E[P^2].
    p2=4*B
    ep=2*m
    var=c['variance']
    cov=k-ep*mu
    if cov*cov!=(p2-ep*ep)*var:
        raise ValueError('Rank-two moment identity does not hold exactly')
    variance=var+(mu-Q).square()
    contact_scale=(p2/variance).sqrt(144)
    first_minus=(ep/contact_scale-(mu-Q))/2
    first_plus=(ep/contact_scale+(mu-Q))/2
    second_minus=(variance-(k-ep*Q)/contact_scale)/2
    second_plus=(variance+(k-ep*Q)/contact_scale)/2
    if min(first_minus.lo,first_plus.lo,second_minus.lo,second_plus.lo)<=0:
        raise ValueError('Exact recovered capacity has no positive two-sided contacts')
    demand_minus=Q-second_minus/first_minus
    demand_plus=Q+second_plus/first_plus
    price_slope=cov/var
    price_constant=ep-price_slope*mu
    if not (demand_minus.lo>=0 and demand_minus.hi<mu<demand_plus.lo
            and (price_constant+price_slope*demand_minus).lo>=0
            and (price_constant+price_slope*demand_plus).lo>=0):
        raise ValueError('Exact inner Cauchy contacts fail the original support')
    inner_gross=(k+ep*Q-(p2*variance).sqrt(144))/2

    def interval(x):
        return [str(x.lo),str(x.hi)]

    descriptor=dict(encoding='exact_algebraic_contract_sturm_and_contact_v1',
                    circle_anchor=[str(anchor_a),str(anchor_t)],
                    parameter='alpha=(anchor_a*(1-z^2)+2*anchor_t*z)/(1+z^2); t=(anchor_t*(1-z^2)-2*anchor_a*z)/(1+z^2)',
                    derivative_polynomial_descending=[str(value) for value in reversed(polynomial)],
                    certified_original_domain_parameter_enclosures=dict(lower=interval(lower_z),upper=interval(upper_z)),
                    exact_optimizer_parameter_root=interval(root_interval),derivative_signs=[1,-1],
                    exact_objective='At the isolated root, retailer profit is (d-alpha)*s*beta*(mu*alpha-s*t+k/2)/(Q*t^3), with Q=mu+s*alpha/t.',
                    retailer_profit_enclosure=interval(profit),capacity_enclosure=interval(Q),
                    exact_inner_law=dict(positive_mass_atoms='The negative and positive Cauchy contacts. On every other original atom the exact probability is zero.',
                        demand_contact_enclosures=[interval(demand_minus),interval(demand_plus)],
                        exact_probability_formula='first_minus^2/second_minus and first_plus^2/second_plus from original moments at the exact Q',
                        gross_revenue='(E[PD]+Q E[P]-sqrt(E[P^2] E[(D-Q)^2]))/2',
                        gross_revenue_enclosure=interval(inner_gross)),
                    optimality='One derivative root on the unchanged closed equation-(21) interval by Sturm isolation; exact positive moment contacts attain the unrestricted inner Cauchy lower bound.')
    return descriptor,c,validation,aa


def solve_sharing_exact(path,output,limit,native):
    import numpy as np
    from moment_market import moment_atoms,moment_distribution_report,moment_pack,moment_positive

    began=time.monotonic()
    deadline=min(began+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    raw=Path(path).read_bytes()
    data=json.loads(raw)
    exact,c,val,alpha_box=exact_sharing(data,native)
    proved=time.monotonic()
    if proved>deadline:
        raise TimeoutError('Shared budget ended before the exact outer / inner proof')
    a=float((alpha_box.lo+alpha_box.hi)/2)
    w0=val['w0_enclosure']
    m,mu,H,k,B,f,d=(float(c[key]) for key in ('m','mu','H','k','beta','f','d'))
    s=math.sqrt(float(c['variance']))
    A=math.sqrt(float(c['radical_squared']))
    U=(2*m*H+k*mu-s*A)/(2*H)
    x=m-(float(w0['lower'])+float(w0['upper']))/2
    t0=math.sqrt(B-x*x);t=math.sqrt(B-a*a)
    q0=mu+s*x/t0;Q=mu+s*a/t
    p=mu*a-s*t+k/2
    r=(d-a)*s*B/(Q*t**3)
    objective=r*p
    names=('s','A','U','x','q0','t0','z0','y0','g0','alpha','q','p','r','v','t','z','y','u')
    vals=dict(zip(names,(s,A,U,x,q0,t0,t0*t0,t0**3,0.,a,Q,p,r,objective,t,t*t,t**3,Q*t**3)))
    recovered=dict(alpha=a,w=m-a,Q=Q,gamma=1-r,w_0=m-x,w_u=m-x,w_l=f,
                   wholesale_price_threshold=U,Q_l=q0,Pi=p,Q_u=mu+s*d/math.sqrt(B-d*d))
    axes=moment_atoms(data,Q)
    n=len(axes['demand'])
    probability=np.zeros(n)
    probability[-2:]=axes['weights']
    cdf=np.cumsum(probability[np.argsort(axes['demand'])])[:-1]
    law=dict(cdf_demand_f64z=moment_pack(cdf),
             gross_revenue=float(probability@(axes['price']*np.minimum(Q,axes['demand']))))
    inner=moment_distribution_report(data,Q,law,axes)
    if not inner['passed'] or not inner['inner_optimal_at_submitted_Q']:
        raise ValueError(inner)
    _,positive_audit=moment_positive(data,Q,axes)
    model_meta=dict(full_model_optimality_proven=True,termination_reason='global_optimality_proof',
                    objective_representation='Sturm-isolated algebraic outer optimizer and exact inner moment contacts',
                    optimization_started_monotonic=began,exact_proof_monotonic=proved,active_optimization_seconds=proved-began,
                    source_model_counts=dict(variables=n,constraints=n+2),raw_status=None)
    output=Path(output)
    output.parent.mkdir(parents=True,exist_ok=True)
    out=dict(instance_id=data['metadata']['instance_id'],status='OPTIMAL_IMPLICIT_EXACT',objective_value=objective,
             numeric_objective_semantics='Binary64 objective of the checked numeric companion. The exact objective is represented in exact_solution.',
             exact_solution=exact,variables=dict(model_variables=vals,recovered=recovered,worst_case_law=law),
             solver_metadata=model_meta,worst_case_check=inner,
             positive_feasible_distribution=dict(positive_atom_masses=positive_audit['positive_probabilities'],
                    smallest_mass=positive_audit['minimum_probability'],max_relative_moment_error=positive_audit['maximum_relative_moment_error'],
                    gross_revenue=positive_audit['independent_inner_gross_revenue'],
                    every_atom_individually_feasible_mass=positive_audit['every_atom_individually_feasible_mass']),
             model_layers=dict(outer_original_independent_contracts=1,inner_original_probability_variables=n,
                               inner_independent_moment_equalities=3,inner_cdf_variables=n-1,inner_order_constraints=n-2,
                               inner_moment_rows=2,terminal_cdf=1,
                               scope='Exact outer Model M and the full fixed-Q inner ambiguity law; binary64 data is a separately checked companion.'),
             runtime_seconds=time.monotonic()-began,total_solve_limit_seconds=limit,
             input_sha256=hashlib.sha256(raw).hexdigest())
    output.write_text(json.dumps(out,separators=(',',':'),allow_nan=False),'utf8')
