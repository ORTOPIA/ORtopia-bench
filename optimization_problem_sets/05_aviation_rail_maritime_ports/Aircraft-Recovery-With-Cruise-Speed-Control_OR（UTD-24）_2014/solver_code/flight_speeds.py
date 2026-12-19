import math

def check_full_source(inp,V):
    d=inp['data'];st=inp['sets'];mp=inp['mappings']
    L,F,P,Ld=(st[k] for k in ('L','F','P','L_d'));S,lp=st['S'],st['L_p']
    n,fo,lo=(mp[k] for k in ('n','f_original','l_o'))
    b0=inp['derived']['B0']
    def require(condition,reason):
        if not condition:raise ValueError(reason)
    z,x,e,v,t,q,U,R,H,B,s,A,D,es = (V[k] for k in ('z','x','ell','v','t','q','U','R','H','B','s','A','D','ell_scalar'))
    violations = []
    def eq(a,b): violations.append(abs(a-b))
    def le(a,b): violations.append(max(0.0,a-b))
    for name, values in V.items():
        for value in values.values():
            require(math.isfinite(value), 'Nonfinite decision')
            if name not in ('B','A','ell_scalar'):
                le(0,value)
            if name in ('z','x'):
                le(abs(value-round(value)),1e-7); le(value,1)
    for l in L:
        eq(A[l],d['d'][l]-d['r'][l]+sum(e[l,f]+t[l,f]+d['t_nc'][l][f]*z[l,f] for f in F))
        eq(D[l],max(A[l],0))
        sw = sum(x[l,j] for j in S[l])
        le(sw,1)
        le(s[l],d['psg'][l]-sum(d['b'][f]*z[l,f] for f in F))
        eq(sum(z[l,f] for f in F),1)
        for f in F:
            k = (l,f)
            eq(v[k]*q[k],z[k]); eq(U[k],v[k]**2)
            eq(R[k],q[k]**2); eq(H[k],R[k]*q[k])
            if z[k]<.5: eq(q[k],0)
            c = d['c'][l][f]
            eq(B[k],d['d_cr'][l]*(c[0]*U[k]+c[1]*v[k]+c[2]*R[k]+c[3]*H[k]))
            eq(v[k]*t[k],d['d_cr'][l]*z[k])
            le(e[k],d['ell_u'][l]*z[k])
            le(d['v_o'][l][f]*z[k],v[k]); le(v[k],d['v_u'][l][f]*z[k])
            le(z[n[l],f]-z[k],sw); le(z[k]-z[n[l],f],sw)
            if f != fo[l]:
                le((d['d'][l]+d['a'][l]+d['t_nc'][l][f])*z[k]+e[k]+t[k],d['d'][n[l]]*z[n[l],f]+e[n[l],f])
        for k in dict.fromkeys([l]+S[l]):
            f = fo[k]
            le((d['d'][k]+d['a'][k]+d['t_nc'][k][f])*z[k,f]+e[k,f]+t[k,f],d['d'][n[l]]*z[n[l],f]+e[n[l],f]+(d['r'][k]+d['ell_u'][k]+d['a'][k])*(1-z[n[l],f]))
        for j in S[l]:
            eq(x[l,j],x[j,l]); le(x[l,j],z[n[j],fo[l]]); le(x[l,j],z[n[l],fo[j]])
    for p in P:
        le(sum(x[l,j] for l in lp[p] for j in S[l]),1)
        eq(z[lo[p],fo[lo[p]]],1)
    for l in Ld: eq(es[l],d['ell_bar'][l])
    incremental = d['kappa']*(math.fsum(B.values())-b0)
    le(incremental,d['C_max'])

    cost=math.fsum(d['w'][l]*D[l]+d['sp'][l]*s[l] for l in L)
    cost+=(d['p_fuel']+d['p_CO2']*d['kappa'])*(math.fsum(B.values())-b0)
    cost+=math.fsum(d['h'][l][j]*x[l,j] for l in L for j in S[l])
    maximum=max(violations,default=0.)
    return dict(passed=maximum<=1.e-7,maximum_absolute_violation=maximum,scalar_checks=len(violations),objective_recomputed=cost,incremental_emissions=incremental)

"""Joint global convex speed assignment for the generated full-load commercial airline rotations."""
import math
import numpy as np


def source_dimensions(inp):
    st=inp['sets'];legs=len(st['L']);f=len(st['F']);p=len(st['P']);ld=len(st['L_d']);edges=sum(map(len,st['S'].values()))
    variables=(9*f+3)*legs+edges+ld
    linear=(4+6*f+f-1+1)*legs+4*edges+ld+1+2*p
    quadratic=5*f*legs;general=(f+1)*legs
    return dict(variables=variables,constraints=linear+quadratic+general,linear=linear,quadratic=quadratic,general=general)


def speed_optimum(inp):
    st=inp['sets'];d=inp['data'];mp=inp['mappings'];flights=st['L'];assigned=mp['f_original'];nxt=mp['n']
    members={l for p in st['P'] for l in st['L_p'][p]}
    if members!=set(flights):raise ValueError('Rotations do not cover every flight')
    for p in st['P']:
        path=st['L_p'][p]
        if path[0]!=mp['l_o'][p] or any(nxt[l]!=j for l,j in zip(path,path[1:])):raise ValueError('Uncovered successor from a fixed initial aircraft')
    if any(d['psg'][l]!=d['b'][assigned[l]] or assigned[nxt[l]]!=assigned[l] for l in flights):raise ValueError('Unverified full-load assignment')
    for l in flights:
        if any(d['b'][assigned[l]]==d['b'][assigned[j]] for j in st['S'][l]):raise ValueError('Identical seating prevents the no-swap proof')
    if any(d['h'][l][j]<0 for l in flights for j in st['S'][l]) or any(d['sp'][l]<0 for l in flights):raise ValueError('Unsupported negative exchange or passenger costs')
    def arr(field,by_type=False):return np.array([d[field][l][assigned[l]] if by_type else d[field][l] for l in flights])
    low,high=arr('v_o',True),arr('v_u',True);distance=arr('d_cr');coef=arr('c',True).T
    if np.any(low<=0) or np.any(low>high) or np.any(coef<0) or np.any(distance<0):raise ValueError('Invalid convex speed domain')
    weight=arr('w');a=arr('d')-arr('r')+arr('t_nc',True)
    if np.any(weight<0):raise ValueError('Negative delay weights')
    price=d['p_fuel']+d['kappa']*d['p_CO2'];B0=inp['derived']['B0'];cap=B0+d['C_max']/d['kappa'];c0,c1,c2,c3=coef
    if price<=0 or d['kappa']<=0:raise ValueError('Invalid monetary units or emissions conversion')
    def fuel(v):return distance*(c0*v*v+c1*v+c2/v**2+c3/v**3)
    def slope(v):return distance*(2*c0*v+c1-2*c2/v**3-3*c3/v**4)
    def minimize_at(mu):
        left=low.copy();right=high.copy()
        for _ in range(46):
            v=(left+right)*.5
            marginal=(price+mu)*slope(v)-weight*(a+distance/v>0)*distance/v**2
            choose=marginal>=0;right=np.where(choose,v,right);left=np.where(choose,left,v)
        return (left+right)*.5
    cap_safe=cap-max(1.e-9,5.e-13*abs(B0))
    v=minimize_at(0);mu=0.
    if math.fsum(fuel(v))>cap_safe:
        left,right=0.,1.
        for _ in range(80):
            if math.fsum(fuel(minimize_at(right)))<=cap_safe:break
            right*=2
        else:raise ValueError('Unable to bracket the common emissions price')
        for _ in range(44):
            mid=(left+right)*.5
            if math.fsum(fuel(minimize_at(mid)))>cap_safe:left=mid
            else:right=mid
        mu=right;v=minimize_at(mu)
    burns=fuel(v);delay=a+distance/v;positive_delay=np.maximum(0,delay)
    grad=(price+mu)*slope(v);movement=weight*distance/v**2
    fraction=np.divide(grad,movement,out=np.zeros_like(v),where=movement>0)
    fraction=np.where(delay>1.e-8,1.,np.where(delay< -1.e-8,0.,np.clip(fraction,0.,1.)))
    derivative=grad-fraction*movement
    # A tangent for fuel and any convex combination of the two delay epigraph
    # branches gives a lower bound throughout the entire permitted speed interval.
    tangent=(price+mu)*burns+fraction*weight*delay+np.minimum(derivative*(low-v),derivative*(high-v))
    lower=math.fsum(tangent)-price*B0-mu*cap
    objective=math.fsum(weight*positive_delay)+price*(math.fsum(burns)-B0)
    return v,dict(global_lower_bound=float(lower),objective=float(objective),emissions_shadow_price=float(mu),emissions_limit=float(d['C_max']),emissions_used=float(d['kappa']*(math.fsum(burns)-B0)))


def coordinates(inp):
    st=inp['sets'];L=st['L'];F=st['F'];S=st['S']
    for name in ('z','x','ell','v','t','q','U','R','H','B','s','A','D','ell_scalar'):
        if name=='x':keys=((l,j) for l in L for j in S[l])
        elif name in ('s','A','D','ell_scalar'):keys=st['L_d'] if name=='ell_scalar' else L
        else:keys=((l,f) for l in L for f in F)
        for k in keys:yield name,k,f"{name}[{','.join(k) if isinstance(k,tuple) else k}]"


def solve_rotations(inp):
    speed,proof=speed_optimum(inp);st=inp['sets'];mp=inp['mappings'];d=inp['data'];V={tag:{} for tag in ('z','x','ell','v','t','q','U','R','H','B','s','A','D','ell_scalar')}
    for l,vel in zip(st['L'],speed):
        vel=float(vel);flighttype=mp['f_original'][l];dur=d['d_cr'][l]/vel
        for f in st['F']:
            assigned=int(f==flighttype);kf=(l,f)
            v=vel if assigned else 0.;q=1/v if assigned else 0.;c=d['c'][l][f];B=d['d_cr'][l]*(c[0]*v*v+c[1]*v+c[2]*q*q+c[3]*q*q*q)
            for tag,val in [('z',assigned),('ell',0.),('v',v),('t',dur*assigned),('q',q),('U',v*v),('R',q*q),('H',q*q*q),('B',B)]:V[tag][kf]=val
        a=d['d'][l]-d['r'][l]+dur+d['t_nc'][l][flighttype];V['s'][l]=0.;V['A'][l]=a;V['D'][l]=max(0.,a)
        for j in st['S'][l]:V['x'][l,j]=0
    V['ell_scalar']=dict(d['ell_bar']);replay=check_full_source(inp,V);dims=source_dimensions(inp)
    gap=abs(replay['objective_recomputed']-proof['global_lower_bound'])
    if not replay['passed'] or gap>1.e-5+1.e-8*abs(replay['objective_recomputed']):raise ValueError((replay,proof))
    values={name:V[tag][k] for tag,k,name in coordinates(inp)}
    assert len(values)==dims['variables']
    return dict(status='optimal',objective_value=replay['objective_recomputed'],decision_values=values,validation=replay,convex_dual_certificate=proof,certified_absolute_gap=gap,
                solver_metadata={'formulation_counts':dims,'numerical_scope':'Full original flight-rotation model solved using exact no-swap reduction and joint convex speed optimization.'})


def check_submission(inp,sub,ctx=None):
    try:
        key=next((k for k in ('decision_values','variables','variable_values') if k in sub),'decision_values');vals=sub[key]
        if ctx and (not isinstance(vals,dict) or ctx.get('name_map',{}).get('variables') or next(coordinates(inp))[2] not in vals):
            from field_alignment import align_variable_values
            names=[name for _,_,name in coordinates(inp)];vals=align_variable_values(ctx,names,vals,key)
            if not isinstance(vals,dict):vals=dict(zip(names,vals,strict=True))
        if not isinstance(vals,dict) or len(vals)!=source_dimensions(inp)['variables']:raise ValueError('Incorrect original variable count')
        V={tag:{} for tag in ('z','x','ell','v','t','q','U','R','H','B','s','A','D','ell_scalar')}
        for tag,k,name in coordinates(inp):
            value=vals[name]
            if type(value) not in (int,float) or not math.isfinite(value):raise ValueError('Invalid source decision '+name)
            V[tag][k]=value
        r=check_full_source(inp,V)
        if 'objective_value' in sub:
            v=float(sub['objective_value'])
            if not math.isfinite(v) or abs(v-r['objective_recomputed'])>1e-6+1e-9*abs(v):raise ValueError('Submitted objective disagrees with the source fuel, delay and exchange costs')
        if ctx and ctx.get('export_values'):ctx['exported_values']=vals
        return r
    except (TypeError,KeyError,ValueError,OverflowError,IndexError) as exc:
        return dict(passed=False,violation=str(exc))
