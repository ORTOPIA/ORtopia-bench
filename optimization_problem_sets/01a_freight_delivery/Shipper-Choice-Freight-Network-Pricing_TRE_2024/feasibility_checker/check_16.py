"""All domains and rows of the selected service-network pricing MILP."""
from fractions import Fraction
from group_04_21_common import Rows, decisions, failure, leaves, require, solver
SOURCE_PATH = None


def freight_values(data):
    import random
    import numpy as np
    n=data['terminals'];s=n-1
    if n<3 or sorted(data['service_chain'])!=list(range(n)) or data['fleet']!=8 or not 24<=data['capacity']<=31:raise ValueError('invalid transport network')
    if data['competitors']!=3 or not (-150<=data['beta_cost_cents']<=-75 and 2<=data['beta_frequency_cents']<=9):raise ValueError('invalid utility scale')
    if len(data['fixed_cost_cents'])!=s or not all(200<=x<=800 for x in data['fixed_cost_cents']):raise ValueError('invalid service costs')
    if data['OD_data']!={'encoding':'seeded_positive_OD_parameters_v1','seed':data['metadata']['seed']}:raise ValueError('invalid OD parameters')
    N=n*(n-1);rng=random.Random('OD_parameters/'+str(data['metadata']['seed']))
    D=np.array(rng.sample(range(90,90+max(91,N)),N));bar=np.array([-rng.randint(100,200) for _ in range(N)])
    comp=np.array([[-x for x in rng.sample(range(550,951),3)] for _ in range(N)])
    # Independently seeded bytes avoid allocating a Python dictionary for all OD-service pairs.
    import hashlib
    costs=10+np.frombuffer(hashlib.shake_256(('lane_costs/'+str(data['metadata']['seed'])).encode()).digest(N*s),dtype=np.uint8).reshape(N,s)%91
    directions=np.array([(u*(n-1)+v-int(v>u),v*(n-1)+u-int(u>v)) for u,v in zip(data['service_chain'],data['service_chain'][1:])],dtype=np.int32)
    digits=np.array([5 if j%2==0 else 6 for j in range(s)],dtype=np.int32)
    return D,bar,comp,costs,directions,digits


def check_freight_families(data,result):
    import math,base64,zlib
    import numpy as np
    D,bar,C,cost,dirs,digits=freight_values(data);A,S=cost.shape;Q=data['capacity'];H=3;T=int(digits.sum());f_cost=np.array(data['fixed_cost_cents'])/100;bc=data['beta_cost_cents']/100;bf=data['beta_frequency_cents']/100
    require(result['instance_id']==data['metadata']['instance_id'],'instance identity')
    sub=result['variables'];require(sub['encoding']=='freight_source_families_little_endian_binary64' and sub['families']==['v','f','f_bits','p','lambda','y_I','y_II','z','y_Ih','y_IIh','x','a'],'source variable descriptors')
    vector=np.frombuffer(zlib.decompress(base64.b64decode(sub['values'],validate=True)),dtype='<f8');require(np.isfinite(vector).all(),'finite solution')
    end=0
    def part(*shape):
        nonlocal end
        start=end;end+=math.prod(shape);return vector[start:end].reshape(shape)
    v,f,b,p,lam,yi,yii,z,yh,yhh,x,aux=part(S),part(S),part(T),part(A),part(A),part(A),part(A),part(A,H),part(A,H),part(A,H),part(A,S),part(A,T)
    tol=1e-6
    require(end==len(vector) and (vector>=-tol).all(),'complete nonnegative solution')
    require(all((np.abs(a-np.rint(a))<=tol).all() for a in (v,f,b,yi,yii,yh,yhh,aux)) and all((a<=1+tol).all() for a in (b,yi,yii,yh,yhh)),'integral and binary domains')
    W=np.where(np.arange(S)%2,7.,3.5);digit_s=np.repeat(np.arange(S),digits);bit=np.concatenate([np.arange(q) for q in digits]);weight=1<<bit
    require(v.sum()<=8+tol and (f<=W*v+tol).all() and (f<=35+tol).all(),'fleet, cycles and frequency caps')
    require(np.allclose(f,np.bincount(digit_s,b*weight),rtol=0,atol=tol),'frequency bits')
    si=np.full(A,-1,dtype=int);si[dirs.ravel()]=np.repeat(np.arange(S),2);eligible=si[:,None]==np.arange(S)
    require((x<=D[:,None]*eligible+tol).all() and (x[dirs,np.arange(S)[:,None]]<=Q*f[:,None]+tol).all(),'all applicable cargo and leg capacities')
    cargo=x.sum(axis=1)
    require((np.abs(cargo+z.sum(axis=1)-D)<tol).all(),'all OD demand balances')
    require((aux<=D[:,None]*b+tol).all() and (aux<=x[:,digit_s]+tol).all() and (aux>=x[:,digit_s]-D[:,None]*(1-b)-tol).all(),'every original integer product row')
    u=bar/100.+bc*p+bf*np.where(si>=0,f[np.maximum(si,0)],0)
    require((lam<=-u+tol).all() and (-u-lam<=20.*yi+tol).all() and (cargo<=D*yii+tol).all() and (yi+yii<=1+tol).all(),'all operator complementarity inequalities')
    U=C/100.
    require((lam[:,None]<=-U+tol).all() and (-U-lam[:,None]<=(-U+1)*yh+tol).all() and (z<=D[:,None]*yhh+tol).all() and (yh+yhh<=1+tol).all(),'all competitor complementarity inequalities')
    val=float(-(np.dot(lam,D)+(U*z).sum()+np.dot(bar/100.,cargo)+bf*(aux*(si[:,None]==digit_s)*weight).sum())/bc-(x*cost/100.).sum()-np.dot(f,f_cost))
    require(math.isfinite(float(result['objective_value'])) and abs(val-float(result['objective_value']))<1e-5,'revenue and cost objective')
    if result.get('status')=='OPTIMAL':
        upper=np.zeros(9)
        for sid,od in enumerate(dirs):
            local=[0.]
            for slots in range(1,9):
                best=0.
                for freq in range(1,1+min(35,int(W[sid]*slots))):
                    revenue=math.fsum(max(0.,(bar[o]/100.+bf*freq-max(U[o]))/(-bc)-cost[o,sid]/100.)*min(D[o],Q*freq) for o in od)-f_cost[sid]*freq
                    best=max(best,revenue)
                local.append(best)
            upper=np.array([max(upper[r-k]+local[k] for k in range(r+1)) for r in range(9)])
        require(abs(upper[-1]-val)<1e-5,'shared-fleet revenue bound')
    return {'passed':True,'objective':val,'evidence':{'variables_checked':int(end),'OD_pairs':A,'services':S,'integer_products_checked':A*T}}


def loop_parameters(data):
    import hashlib,numpy as np
    n=data['terminals'];seed=data['metadata']['seed']
    if n<3 or data['vessel_cycle']!='0,1,...,n-1,0' or data['fleet']!=8 or data['beta_cost_cents']!=-100 or data['competitors']!=3:raise ValueError('invalid round service')
    def field(key,a,b):
        raw=hashlib.shake_256(('freight-loop/'+str(seed)+'/'+key).encode()).digest(n*(n-1))
        return a+np.frombuffer(raw,dtype=np.uint8).astype(np.int16).reshape(n,n-1)%(b-a+1)
    demand=field('demand',1,5);bar=-field('operator-utility',100,200)
    best=-field('best-competing-utility',550,750);cost=field('lane-cost',10,90)
    # Other competitive offers are strictly below the best one.
    # Their finite costs are recovered from the two published gaps in each OD.
    if data['other_competitor_gaps_cents']!=[42,126]:raise ValueError('missing competitor utilities')
    return demand,bar,best,cost

def loop_capacity(cargo):
    import numpy as np
    n,width=cargo.shape
    leg_ids=(np.arange(n,dtype=np.int32)[:,None]+np.arange(1,n,dtype=np.int32)[None,:])
    out=cargo.sum(axis=1,dtype=np.int64)
    arrivals=np.bincount((leg_ids%n).ravel(),weights=cargo.ravel(),minlength=n)
    before_first=cargo[leg_ids>=n].sum(dtype=np.int64)
    return before_first+np.cumsum(out-arrivals)

def make_loop_market(identifier,seed,n=None):
    n=n or 1001+int(identifier[-2:])-1;N=n*(n-1)
    data=dict(metadata=dict(instance_id=identifier,size='large',seed=seed,generator='code',
                            layout='single_circular_vessel_service',scale=19*N+7,size_axis='full source decision columns'),
              terminals=n,vessel_cycle='0,1,...,n-1,0',fleet=8,beta_cost_cents=-100,
              beta_frequency_cents=3+seed%6,fixed_cost_cents=200+seed%401,competitors=3,
              other_competitor_gaps_cents=[42,126],OD_parameter_encoding='independent SHAKE256 fields in clockwise leg-count order')
    dem,*_=loop_parameters(data)
    peak=int(max(loop_capacity(dem)));data['capacity']=(peak+27)//28
    return data

def _explicit_loop(policy, data, demand, utility, competing, cost):
    import math
    import numpy as np
    n = data['terminals']
    rows, bits = policy['od'], policy['f_bits']
    v, f = policy['v'], policy['f']
    def number(x):
        return type(x) in (float,int) and math.isfinite(x)
    def binary(x):
        return type(x) is int and x in (0,1)
    require(type(f) is int and type(v) is int and type(bits) is list and len(bits)==5
            and all(binary(b) for b in bits) and sum(b << i for i,b in enumerate(bits)) == f,
            'Invalid frequency decomposition')
    require(type(rows) is list and len(rows)==n*(n-1), 'Incomplete market table')
    cargo = np.zeros(demand.shape)
    cents = np.zeros(demand.shape)
    seen = set()
    gaps = [0]+data["other_competitor_gaps_cents"]
    for r in rows:
        require(type(r) is dict and set(r)=={"i","j","x","p","lambda","a","z","y_I","y_II","y_I_h","y_II_h"},
                "Incorrect OD columns")
        i,j = r["i"],r["j"]
        require(type(i) is int and type(j) is int and 0<=i<n and 0<=j<n and i!=j and
                (i,j) not in seen, "Missing, duplicate or invalid OD pair")
        seen.add((i,j))
        h = (j-i)%n - 1
        x, z, price, lam = r["x"], r["z"], r["p"], r["lambda"]
        for key,length in (("z",3),("a",len(bits)),("y_I_h",3),("y_II_h",3)):
            require(type(r[key]) is list and len(r[key])==length, "Invalid auxiliary dimensions")
        require(all(number(t) and t>=0 for t in [x,price,lam,*z,*r["a"]]), "Invalid amount or price")
        require(abs(x+sum(z)-demand[i,h]) <= 1e-8 and
                all(abs(a-b*x)<=1e-8 for a,b in zip(r["a"],bits)), "OD balance or frequency product")
        cash = 100*price
        slack = cash - utility[i,h] - f*data["beta_frequency_cents"] - 100*lam
        channels = [(x,slack,r["y_I"],r["y_II"])]
        for t,gap in enumerate(gaps):
            channels.append((z[t],gap-competing[i,h]-100*lam,r["y_I_h"][t],r["y_II_h"][t]))
        for flow,delta,a,b in channels:
            require(binary(a) and binary(b) and a+b<=1 and -1e-8<=delta<=2000*a+1e-8
                    and flow<=demand[i,h]*b+1e-8, "Choice complementarity or indicator mismatch")
        cargo[i,h] = x
        cents[i,h] = cash
    return dict(weekly_sailings=f, allocated_vessels=v, assigned_cargo=cargo.tolist(), price_cents=cents.tolist())


def solve_loop_market(data,submitted=None):
    import base64,zlib,math,numpy as np
    n=data['terminals'];D,bar,other,cost=loop_parameters(data);q=data['capacity']
    gain=data['beta_frequency_cents'];overhead=data['fixed_cost_cents']
    if data['OD_parameter_encoding']!='independent SHAKE256 fields in clockwise leg-count order' or q<1 or gain<=0 or overhead<=0:
        raise ValueError('invalid OD law or economics')
    def encode(a):return base64.b64encode(zlib.compress(a.tobytes())).decode('ascii')
    def decode(v,dtype):
        if isinstance(v,list):a=np.asarray(v,dtype=np.float64)
        else:a=np.frombuffer(zlib.decompress(base64.b64decode(v,validate=True)),dtype=dtype)
        if a.size!=D.size or not np.isfinite(a).all():raise ValueError('missing or nonfinite OD decisions')
        return a.reshape(D.shape)
    if submitted is None:
        f=28;v=8;cargo=D;price=bar+gain*f-other
    else:
        policy=submitted['variables']
        if set(policy)=={"v","f","f_bits","od"}:
            policy=_explicit_loop(policy,data,D,bar,other,cost)
        f=policy['weekly_sailings'];v=policy['allocated_vessels']
        if submitted.get('instance_id')!=data['metadata']['instance_id'] or type(f) is not int or type(v) is not int or not (0<=f<=35 and 0<=v<=8 and 2*f<=7*v):
            raise ValueError('invalid fleet or frequency')
        cargo=decode(policy['assigned_cargo'],'|u1');price=decode(policy['price_cents'],'<i2')
    if np.any(cargo<0) or np.any(cargo>D) or np.any(price<0) or (not f and np.any(cargo)) or (f and np.any(cargo!=np.rint(cargo))) or np.max(loop_capacity(cargo))>q*f+1e-8:
        raise ValueError('shipment, original integer frequency-product or shared onboard capacity')
    operator=bar+gain*f-price
    if np.any((cargo>0)&(operator<other-1e-8)) or np.any((cargo<D)&(operator>other+1e-8)) or np.any(np.maximum(operator,other)>1e-8) or np.any(np.maximum(operator,other)-operator>2000+1e-8):
        raise ValueError('shipper utility-maximizing choice or original complementarity')
    value=(np.sum((price.astype(np.float64)-cost)*cargo)-f*overhead)/100
    # Even if all OD demand could be carried without vessel capacity bounds,
    # its feasible price on a served lane cannot exceed its indifference fare.
    # This bounds each frequency. All unit margins in this instance are positive.
    total_d=int(D.sum());base=int(np.sum((bar-other-cost).astype(np.int64)*D))
    if np.min(bar-other-cost)<0:raise ValueError('negative initial margin unsupported by this bound')
    upper=max((base+h*(gain*total_d-overhead))/100 for h in range(29))
    if submitted is None:
        if abs(value-upper)>1e-7:raise ArithmeticError('joint dispatch does not meet the every-frequency bound')
        return dict(instance_id=data['metadata']['instance_id'],status='OPTIMAL',objective_value=value,
                    variables=dict(weekly_sailings=f,allocated_vessels=v,price_cents=encode(price.astype('<i2')),assigned_cargo=encode(cargo.astype('u1'))),
                    solver_metadata=dict(objective_upper_bound=upper,variables=19*D.size+7,constraints=33*D.size+n+4))
    if 'objective_value' in submitted and (not math.isfinite(float(submitted['objective_value'])) or abs(float(submitted['objective_value'])-value)>1e-6):raise ValueError('incorrect aggregate profit')
    if submitted.get('status')=='OPTIMAL' and abs(value-upper)>1e-6:raise ValueError('suboptimal circular service plan')
    return dict(passed=True,objective=value,upper_bound=upper,origin_destination_markets=D.size)


def check(data,result,source_path=None):
    try:
        if data.get('metadata',{}).get('layout')=='single_circular_vessel_service':return solve_loop_market(data,result)
        if data.get('metadata',{}).get('layout')=='shared_freight_chain':return check_freight_families(data,result)
        c=solver(__file__,source_path or SOURCE_PATH).validate_encoding(data)
        d=data['data'];digits=data['derived']['digit_indices']
        arcs,services,types,competitors=(c[k] for k in ('arcs','services','types','competitors'))
        x=decisions(result);rows=Rows();expected=set()
        def tree(value):
            if isinstance(value,dict):
                require(bool(value),'Unexpected empty decision subtree')
                for child in value.values():tree(child)
            else:require(not isinstance(value,list),'Decision indices must use named objects')
        tree(x);flat=dict(leaves(x))
        require(set(x)=={'v','f','p','x','z','f_bits','a','lambda','y_I','y_II','y_Ih','y_IIh'},'Incorrect variable families')
        def var(f,*indices):
            key=(f,)+tuple(map(str,indices));expected.add(key)
            require(key in flat,'Missing decision '+repr(key))
            return flat[key]
        def domain(f,indices,integer=False,binary=False):
            rows.domain(repr((f,)+indices),var(f,*indices),0,1 if binary else None,integer or binary)
        def coef(v):return float(Fraction(v))
        for s in services:
            for k in types:
                domain('v',(s,k),True);domain('f',(s,k),True)
                for b in digits[s][k]:domain('f_bits',(s,k,b),binary=True)
        for i,j in arcs:
            for f in ('p','lambda'):domain(f,(i,j))
            for f in ('y_I','y_II'):domain(f,(i,j),binary=True)
            for h in competitors:
                domain('z',(i,j,h))
                for f in ('y_Ih','y_IIh'):domain(f,(i,j,h),binary=True)
            for s in services:
                for k in types:
                    domain('x',(i,j,s,k))
                    for b in digits[s][k]:domain('a',(i,j,s,k,b),True)
        require(set(flat)==expected,'Unknown decision coordinates outside the model index sets')
        for k in types:
            rows.le('c2 fleet '+k,sum(var('v',s,k) for s in services),coef(d['V'][k]))
        for s in services:
            for k in types:
                freq=var('f',s,k)
                rows.le('c3 frequency '+s+k,freq,coef(c['W'][s,k])*var('v',s,k))
                rows.eq('c20 binary expansion '+s+k,freq,sum((1<<b)*var('f_bits',s,k,b) for b in digits[s][k]))
                rows.le('c56 frequency cap '+s+k,freq,35)
                for leg in c['leg_ids'][s]:
                    used=sum(var('x',i,j,s,k) for i,j in arcs if d['delta'][i][j][s][leg])
                    rows.le('c4 capacity '+s+k+leg,used,coef(d['Q'][k])*freq)
        objective_terms=[]
        multiplier=-Fraction(1)/Fraction(d['beta_c'])
        for s in services:
            for k in types:objective_terms.append(-coef(d['c_FIX'][s][k])*var('f',s,k))
        for i,j in arcs:
            demand=coef(d['D'][i][j]);lam=var('lambda',i,j)
            cargo=sum(var('x',i,j,s,k) for s in services for k in types)
            rows.eq('c9 demand '+i+j,cargo+sum(var('z',i,j,h) for h in competitors),demand)
            utility=coef(d['bar_U_O'][i][j])+coef(d['beta_c'])*var('p',i,j)
            objective_terms.append(float(multiplier*Fraction(d['D'][i][j]))*lam)
            for s in services:
                for k in types:
                    flow=var('x',i,j,s,k)
                    if d['phi'][i][j][s]:utility+=coef(d['beta_f'])*var('f',s,k)
                    rows.le('c5 applicability '+i+j+s+k,flow,demand*sum(d['delta'][i][j][s].values()))
                    objective_terms.append(float(multiplier*Fraction(d['bar_U_O'][i][j])-Fraction(d['c_VAR'][i][j][s][k]))*flow)
                    for b in digits[s][k]:
                        aux=var('a',i,j,s,k,b);bit=var('f_bits',s,k,b)
                        rows.le('c21 product bit',aux,demand*bit)
                        rows.le('c22 product flow',aux,flow)
                        rows.le('c23 product lower',flow-demand*(1-bit),aux)
                        objective_terms.append(float(multiplier*Fraction(d['beta_f'])*d['phi'][i][j][s]*(1<<b))*aux)
            rows.le('c24 operator utility',lam,-utility)
            rows.le('c25 operator utility slack',-utility-lam,coef(d['M_I'][i][j])*var('y_I',i,j))
            rows.le('c26 operator flow',cargo,coef(d['M_II'][i][j])*var('y_II',i,j))
            rows.le('c27 operator complementarity',var('y_I',i,j)+var('y_II',i,j),1)
            for h in competitors:
                uh=coef(d['U_h'][i][j][h]);flow=var('z',i,j,h)
                rows.le('c28 competitor utility',lam,-uh)
                rows.le('c29 competitor utility slack',-uh-lam,coef(d['M_Ih'][i][j][h])*var('y_Ih',i,j,h))
                rows.le('c30 competitor flow',flow,coef(d['M_IIh'][i][j][h])*var('y_IIh',i,j,h))
                rows.le('c31 competitor complementarity',var('y_Ih',i,j,h)+var('y_IIh',i,j,h),1)
                objective_terms.append(float(multiplier*Fraction(d['U_h'][i][j][h]))*flow)
        import math
        return rows.finish(math.fsum(objective_terms),result,formulation='selected service-network pricing MILP, original finite M and integer digit-product domains',variable_count=len(expected))
    except Exception as exc:
        return failure(exc)
