#!/usr/bin/env python3
"""Pure-data verifier. CLI: --instance FILE --output FILE.
Save beside offline_tests.py as verifier.py. No generator/solver imports.
Acceptance is restricted to the supplied, seed-bound ten-instance campaign.
"""
import itertools
import math
import random

PINS = {
    'model': '48f1936830736e63061c334731f926468818f59465df7afaf8f95f42a7995f5f',
    'spec': '91efb7b03c7a74380119bff7d64a3be5a573f6ea4cca7af45da87b65c13b2129',
    'generator': '6e7052568465a559a8769600dfef8c11f4d644e6f1cedbb514f704c197403bcc',
    'solver': '534403828a23c672b32e1270b3f886bc703ee8b030fe3aafb79badb55cd51902',
    'source_review': '74c59482cf5523915115a6ac9a282a11b52cc9e48fec89157cfb6a7ad2b6b203'
}
BASE_SEED = 20260727
MAX_BYTES = 4 * 1024 * 1024
PROFILES = {}
for _size, _number, _n, _d, _s, _offset in [('small',3,5,4,3,0), ('medium',4,10,9,5,3), ('large',3,20,19,10,7)]:
    for _j in range(_number):
        PROFILES[f'{_size}_{_j+1:02d}'] = (_size, _n, 2, _d, _s, BASE_SEED+_offset+_j)
AXES = {
 'x':['origin','destination','pair_index'], 'y':['origin','destination','pair_index'],
 'hat_y':['origin','destination','pair_index'], 'z':['customer','pair_index'],
 'u':['pair_index'], 'e':['node','pair_index'], 'w':['node','pair_index'],
 'lambda':['customer','pair_index'], 'omega':['node','pair_index','scenario_index'],
 'delta_minus':['customer','scenario_index'], 'delta_plus':['customer','scenario_index'],
 'delta':['pair_index','scenario_index'], 'tau':['node','pair_index','scenario_index'],
 'hat_tau':['node','pair_index','scenario_index'], 'phi':['node','scenario_index'],
 'bar_tau':['node','pair_index','scenario_index'], 'alpha':['customer','scenario_index'],
 'beta':['customer','scenario_index'], 'gamma':['customer','pair_index','scenario_index']}

class Rejection(ValueError):
    def __init__(self, code, detail):
        super().__init__(detail)
        self.code = code

def need(ok, code, detail):
    if not ok:
        raise Rejection(code, detail)

def number(x, path='number'):
    need(type(x) in (int, float), 'schema.number', path)
    try:
        ok = math.isfinite(x) and math.isfinite(float(x))
    except (OverflowError, ValueError):
        ok = False
    need(ok, 'schema.number', path)
    return x

def integer(x, path):
    need(type(x) is int, 'schema.integer', path)
    return x

def exact(obj, keys, path):
    need(type(obj) is dict and set(obj) == set(keys), 'schema.keys', path)
    return obj


def counts(n,m,d,S):
    a = n*n+n+1
    b = m*(3*a+n+1)+S*n*(m+2)
    g = n*m
    c = 2*(n+1)*m+S*(m*(4*n+5)+3*n+1)
    r0 = m*(5*n+7+(6*n+1)*d)+4*n-d
    rs = m*(4*n*n+11*n+6+(6*n+2)*d)+9*n
    return dict(arcs=a, variables=b+g+c, binary_variables=b, general_integer_variables=g,
                continuous_variables=c, first_stage_constraints=r0,
                constraints_per_scenario=rs, constraints=r0+S*rs)

def preprocess(data):
    fields = ('n drone_eligible_customers vehicle_pairs scenarios network speed_distributions '
              'drone_speed demand truck_service_time drone_service_time drone_capacity battery_capacity '
              'launch_time retrieval_time window_start window_end depot_window_end source_constants '
              'costs derived formula_sources big_m truck_capacity metadata').split()
    exact(data, fields, 'root')
    meta = data['metadata']
    need(type(meta) is dict, 'schema.metadata', 'object required')
    ident = meta.get('instance_id')
    need(type(ident) is str and ident in PROFILES, 'provenance.profile', 'unrecognized instance identifier')
    size,n,m,d,S,seed = PROFILES[ident]
    need(integer(data['n'],'n') == n, 'provenance.profile', 'n')
    need(meta.get('size') == size and type(meta.get('seed')) is int and meta['seed'] == seed,
         'provenance.profile', 'size or seed')
    N,Nc,Ns,Ne = list(range(n+2)),list(range(1,n+1)),list(range(n+1)),list(range(1,n+2))
    A = [(i,j) for i in Ns for j in Ne if i != j]
    Nd = data['drone_eligible_customers']
    need(type(Nd) is list and all(type(i) is int for i in Nd), 'schema.eligibility', 'integer array')
    need(len(Nd)==d and len(set(Nd))==d and set(Nd)<=set(Nc), 'schema.eligibility', 'subset/cardinality')
    K,Xi = data['vehicle_pairs'],data['scenarios']
    for ids,count,path in [(K,m,'vehicle_pairs'),(Xi,S,'scenarios')]:
        need(type(ids) is list and len(ids)==count and all(type(x) is str for x in ids)
             and len(set(ids))==count, 'schema.identifiers', path)
    C = counts(n,m,d,S)
    need(C['variables']<=6000 and C['constraints']<=100000, 'budget.model', str(C))
    need(integer(meta.get('scale'),'metadata.scale')==C['variables'], 'schema.scale', ident)
    exact(data['source_constants'], ['depot_truck_service_time'], 'source_constants')
    need(number(data['source_constants']['depot_truck_service_time'])==0, 'source_constant', 's_0 must be zero')
    need(data['formula_sources']==[], 'schema.formula_sources', 'pipeline ledger must be empty')
    derived = exact(data['derived'], ['scenario_count','scenario_weight','truck_distance','drone_distance','truck_speed'], 'derived')
    need(integer(derived['scenario_count'],'scenario_count')==S, 'derived.scenarios', 'count')
    need(number(derived['scenario_weight'])==1/S, 'derived.scenarios', 'equal sample weight')
    exact(data['network'], ['locations'], 'network')
    loc = exact(data['network']['locations'], map(str,N), 'locations')
    for i in N:
        point=loc[str(i)]
        need(type(point) is list and len(point)==2, 'schema.location', str(i))
        for a in point:
            number(a,'coordinate')
    need(loc['0']==loc[str(n+1)], 'derived.depot', 'depot copies differ')
    def arc_table(obj,path):
        exact(obj,map(str,Ns),path)
        for i in Ns:
            exact(obj[str(i)], [str(j) for j in Ne if j!=i], path+'.'+str(i))
        return {(i,j):obj[str(i)][str(j)] for i,j in A}
    rraw = arc_table(derived['truck_distance'],'truck_distance')
    draw = arc_table(derived['drone_distance'],'drone_distance')
    laws = arc_table(data['speed_distributions'],'speed_distributions')
    exact(derived['truck_speed'],Xi,'truck_speed')
    speeds = {q:arc_table(derived['truck_speed'][s], 'truck_speed.'+s) for q,s in enumerate(Xi)}
    r,rd,v = {},{},{}
    for i,j in A:
        dx,dy = (loc[str(i)][h]-loc[str(j)][h] for h in range(2))
        r[i,j],rd[i,j] = abs(dx)+abs(dy),math.hypot(dx,dy)
        for actual,wanted,label in [(rraw[i,j],r[i,j],'truck'),(draw[i,j],rd[i,j],'drone')]:
            number(actual)
            need(math.isclose(actual,wanted,rel_tol=1e-12,abs_tol=0), 'derived.metric', f'{label}:{i},{j}')
        law = exact(laws[i,j], ['support','probabilities','uniforms'], 'law')
        a,b = law['support'],law['probabilities']
        need(type(a) is list and type(b) is list and len(a)==len(b)==2, 'schema.law', 'two-point profile')
        for z in a+b:
            number(z)
        need(0<a[0]<a[1] and min(b)>0 and abs(math.fsum(b)-1)<=1e-12, 'schema.law', 'support/probabilities')
        exact(law['uniforms'],Xi,'uniforms')
        cdf=[math.fsum(b[:h+1]) for h in range(2)]
        for q,s in enumerate(Xi):
            u=number(law['uniforms'][s])
            need(0<=u<1, 'schema.uniform', s)
            h=next((h for h,c in enumerate(cdf) if u<c),None)
            need(h is not None, 'derived.inverse_cdf', 'uncovered draw')
            value=number(speeds[q][i,j])
            need(value==a[h], 'derived.inverse_cdf', f'{i},{j},{q}')
            v[i,j,q]=value
    def table(name,indices,positive=False):
        obj=exact(data[name],map(str,indices),name)
        result={i:number(obj[str(i)],name) for i in indices}
        if positive:
            need(all(x>0 for x in result.values()), 'nondegeneracy.positive', name)
        return result
    demand=table('demand',Nc,True)
    service=table('truck_service_time',Nc,True)
    service[0]=0
    ds=table('drone_service_time',Nd,True)
    lo,hi=table('window_start',Nc),table('window_end',Nc)
    need(all(lo[i]<hi[i] for i in Nc), 'nondegeneracy.windows', 'positive widths required by profile')
    scalars={key:number(data[key],key) for key in ('drone_speed','truck_capacity','drone_capacity','battery_capacity','launch_time','retrieval_time','big_m','depot_window_end')}
    need(all(x>0 for x in scalars.values()), 'nondegeneracy.positive', 'physical scalars')
    c=exact(data['costs'], ['truck_distance','drone_time','deployment','earliness','lateness','return_lateness'], 'costs')
    for key in ('truck_distance','drone_time','deployment','earliness','lateness'):
        need(number(c[key],key)>0, 'nondegeneracy.cost', key)
    exact(c['return_lateness'],K,'return_lateness')
    ck={k:number(c['return_lateness'][name]) for k,name in enumerate(K)}
    need(c['earliness']<c['lateness']<min(ck.values()), 'source.penalty_order', 'c^k > c^l > c^e')
    return dict(instance_id=ident,n=n,N=N,Nc=Nc,Ns=Ns,Ne=Ne,A=A,Nd=sorted(Nd),eligible=set(Nd),K=K,Xi=Xi,m=m,S=S,
      scenario_weight=1/S,truck_distance=r,drone_travel={a:rd[a]/data['drone_speed'] for a in A},
      truck_travel={(i,j,q):r[i,j]/v[i,j,q] for i,j in A for q in range(S)},
      demand=demand,W=data['truck_capacity'],Wd=data['drone_capacity'],B=data['battery_capacity'],service=service,
      drone_service=ds,launch=data['launch_time'],retrieval=data['retrieval_time'],M=data['big_m'],lower=lo,upper=hi,
      depot_end=data['depot_window_end'],c=c['truck_distance'],chat=c['drone_time'],c0=c['deployment'],
      ce=c['earliness'],cl=c['lateness'],ck=ck,expected_counts=C)

def replay_primitives(data,p):
    """Independent replay of the supplied campaign's documented PRNG stream.
    This checks reproducibility, not authenticity or statistical independence.
    No routing, witness, generator checker, or generator module is executed.
    """
    _,n,m,d,S,seed=PROFILES[p['instance_id']]
    g=random.Random(seed)
    eligible=sorted(g.sample(range(1,n+1),d))
    loc={'0':[0.0,0.0]}
    attempts=0
    for i in range(1,n+1):
        for trial in range(10000):
            attempts+=1
            point=[g.uniform(-6,6),g.uniform(-6,6)]
            if all(math.dist(point,old)>=0.35 for old in loc.values()):
                loc[str(i)]=point
                break
        else:
            raise Rejection('provenance.replay','coordinate rejection budget')
    loc[str(n+1)]=loc['0'].copy()
    pairs=[f'pair_{k+1:02d}' for k in range(m)]
    scenarios=[f'scenario_{q+1:02d}' for q in range(S)]
    def arcs(fn):
        return {str(i):{str(j):fn(i,j) for j in range(1,n+2) if j!=i} for i in range(n+1)}
    truck=arcs(lambda i,j:sum(abs(loc[str(i)][h]-loc[str(j)][h]) for h in range(2)))
    drone=arcs(lambda i,j:math.hypot(loc[str(i)][0]-loc[str(j)][0],loc[str(i)][1]-loc[str(j)][1]))
    laws=arcs(lambda i,j:None)
    sampled={s:arcs(lambda i,j:None) for s in scenarios}
    for i,j in p['A']:
        low=g.uniform(18,28)
        support=[low,low+g.uniform(8,18)]
        probability=g.uniform(.40,.60)
        probabilities=[probability,1-probability]
        uniforms={}
        for s in scenarios:
            u=g.random()
            uniforms[s]=u
            sampled[s][str(i)][str(j)]=support[0 if u<probability else 1]
        laws[str(i)][str(j)]=dict(support=support,probabilities=probabilities,uniforms=uniforms)
    demand={str(i):g.uniform(.8,1.6) for i in range(1,n+1)}
    service={str(i):g.uniform(.40,.90) for i in range(1,n+1)}
    ds={str(i):g.uniform(.30,.55) for i in eligible}
    lo={str(i):g.uniform(.15,.55*n) for i in range(1,n+1)}
    hi={str(i):lo[str(i)]+g.uniform(.35,1.10) for i in range(1,n+1)}
    ce=g.uniform(.35,.85)
    cl=ce+g.uniform(.8,1.6)
    expected=dict(n=n,drone_eligible_customers=eligible,vehicle_pairs=pairs,scenarios=scenarios,
      network={'locations':loc},speed_distributions=laws,drone_speed=g.uniform(50,65),demand=demand,
      truck_service_time=service,drone_service_time=ds,drone_capacity=g.uniform(1.7,2.4),battery_capacity=g.uniform(1.1,1.5),
      launch_time=g.uniform(.12,.28),retrieval_time=g.uniform(.10,.25),window_start=lo,window_end=hi,
      depot_window_end=g.uniform(.40*n,.70*n),source_constants={'depot_truck_service_time':0},
      costs={'truck_distance':g.uniform(.7,1.3),'drone_time':g.uniform(.25,.75),'deployment':g.uniform(4,10),
             'earliness':ce,'lateness':cl,'return_lateness':{k:cl+g.uniform(1,2.5) for k in pairs}},
      derived={'scenario_count':S,'scenario_weight':1/S,'truck_distance':truck,'drone_distance':drone,'truck_speed':sampled},formula_sources=[])
    mt=max(truck[str(i)][str(j)]/laws[str(i)][str(j)]['support'][0] for i,j in p['A'])
    md=max(drone[str(i)][str(j)]/expected['drone_speed'] for i,j in p['A'])
    H=(n+2)*(max(service.values())+mt+2*md+max(ds.values())+expected['launch_time']+expected['retrieval_time'])
    expected['big_m']=4*(H+max(hi.values())+expected['depot_window_end']+expected['drone_capacity']+expected['battery_capacity']+max(demand.values())+1)
    target=g.uniform(.82,.92)
    # Compare fields, not an instance-supplied success flag or hash alone.
    for key,value in expected.items():
        need(data[key]==value,'provenance.replay',key)
    q=data['metadata']['generation_validation']['quality_contract']
    expected_hash=digest(expected)
    need(q.get('frozen_data_sha256')==expected_hash==digest(frozen(data)), 'provenance.checkpoint', 'frozen data hash')
    return dict(seed=seed,frozen_sha256=expected_hash,coordinate_draw_attempts=attempts,
                capacity_target=target,constructed_schedule_envelope=H)

# Small affine algebra. Keys are data tuples, never expression objects.
class Linear:
    def __init__(self,terms=None,constant=0):
        self.terms={k:v for k,v in (terms or {}).items() if v!=0}
        self.constant=constant
    def __add__(self,other):
        other=as_linear(other)
        t=self.terms.copy()
        for k,v in other.terms.items():
            t[k]=t.get(k,0)+v
        return Linear(t,self.constant+other.constant)
    __radd__=__add__
    def __neg__(self):
        return Linear({k:-v for k,v in self.terms.items()},-self.constant)
    def __sub__(self,other):
        return self+-as_linear(other)
    def __rsub__(self,other):
        return as_linear(other)+-self
    def __mul__(self,value):
        number(value,'affine multiplier')
        return Linear({k:v*value for k,v in self.terms.items()},self.constant*value)
    __rmul__=__mul__
    def __truediv__(self,value):
        return self*(1/number(value))
    def __le__(self,other):
        return Relation(self-as_linear(other),'<=')
    def __ge__(self,other):
        return Relation(as_linear(other)-self,'<=')
    def __eq__(self,other):
        return Relation(self-as_linear(other),'=')
    def __bool__(self):
        raise TypeError('Affine expressions are not Boolean values')

def as_linear(x):
    return x if isinstance(x,Linear) else Linear(constant=number(x))

def lsum(items):
    terms={}
    constant=0
    for item in items:
        item=as_linear(item)
        constant+=item.constant
        for k,v in item.terms.items():
            terms[k]=terms.get(k,0)+v
    return Linear(terms,constant)

class Relation:
    def __init__(self,expression,sense):
        self.expression,self.sense=expression,sense
    def __bool__(self):
        raise TypeError('Rows are not Boolean values')

class Matrix:
    """Data-only row recorder; deliberately has no optimize or environment API."""
    def __init__(self):
        self.columns={}
        self.rows={}
        self.objective=Linear()
        self.sense=None
    def addVars(self,*indices,vtype='C',lb=0,ub=1e100,name):
        block={}
        for choice in itertools.product(*indices):
            index=tuple(v for part in choice for v in (part if type(part) is tuple else (part,)))
            key=(name,)+index
            need(key not in self.columns,'matrix.duplicate_column',str(key))
            self.columns[key]=(vtype,lb,None if ub==1e100 else ub)
            block[index[0] if len(index)==1 else index]=Linear({key:1})
        return block
    def addConstr(self,row,name):
        need(isinstance(row,Relation),'matrix.row_type',name)
        need(name not in self.rows,'matrix.duplicate_row',name)
        self.rows[name]=(row.sense,row.expression.terms,-row.expression.constant)
    def setObjective(self,expression,sense):
        self.objective=as_linear(expression)
        self.sense=sense
    def update(self):
        pass
    @property
    def NumVars(self):
        return len(self.columns)
    @property
    def NumConstrs(self):
        return len(self.rows)
    @property
    def NumBinVars(self):
        return sum(t=='B' for t,lo,hi in self.columns.values())
    @property
    def NumIntVars(self):
        return sum(t in ('B','I') for t,lo,hi in self.columns.values())

def domains(p):
    result={}
    def put(f,axes,kind='C',lo=0,hi=None):
        for parts in itertools.product(*axes):
            key=tuple(v for part in parts for v in (part if type(part) is tuple else (part,)))
            result[(f,)+key]=(kind,lo,hi)
    K,Q=range(p['m']),range(p['S'])
    for f in ('x','y','hat_y'):
        put(f,[p['A'],K],'B',0,1)
    put('z',[p['Nc'],K],'B',0,1)
    put('u',[K],'B',0,1)
    put('e',[p['Ns'],K],'C',0,p['B'])
    put('w',[p['Ns'],K],'C',0,p['Wd'])
    put('lambda',[p['Nc'],K],'I',1,p['n'])
    for f in ('omega','bar_tau'):
        put(f,[p['Ns'],K,Q])
    for f in ('tau','hat_tau'):
        put(f,[p['Ne'],K,Q])
    for f in ('delta_minus','delta_plus'):
        put(f,[p['Nc'],Q])
    put('delta',[K,Q])
    put('phi',[p['Ns'],Q])
    for f in ('alpha','beta'):
        put(f,[p['Nc'],Q],'B',0,1)
    put('gamma',[p['Nc'],K,Q],'B',0,1)
    return result

def formulate(p):
    """Independent expansion of the selected equations, not extracted code."""
    model=Matrix()
    model.columns=domains(p)
    def V(f,*key):
        need((f,)+key in model.columns,'matrix.off_domain',str((f,)+key))
        return Linear({(f,)+key:1})
    def row(f,key,left,right,equal=False):
        name=f+'['+','.join(map(str,key))+']'
        model.addConstr(as_linear(left)==right if equal else as_linear(left)<=right,name)
    def band(f,key,target,center,radius):
        row(f+'_lower',key,center-radius,target)
        row(f+'_upper',key,target,center+radius)
    n,A,Nc,Ns,Nd=p['n'],p['A'],p['Nc'],p['Ns'],p['Nd']
    K,Q=range(p['m']),range(p['S'])
    M,B=p['M'],p['B']
    s,ds,td,tt=p['service'],p['drone_service'],p['drone_travel'],p['truck_travel']
    incoming,outgoing={},{}
    for f in ('x','y','hat_y'):
        for i in p['N']:
            for k in K:
                incoming[f,i,k]=lsum(V(f,a,b,k) for a,b in A if b==i)
                outgoing[f,i,k]=lsum(V(f,a,b,k) for a,b in A if a==i)
    def I(f,i,k): return incoming[f,i,k]
    def O(f,i,k): return outgoing[f,i,k]
    def HIN(i,k): return lsum(V('hat_y',a,b,k) for a,b in A if b==i and a in Nd)
    def HOUT(i,k): return lsum(V('hat_y',a,b,k) for a,b in A if a==i and b in Nd)
    for i in Nc:
        served=lsum(I('x',i,k)+I('y',i,k) for k in K)
        row('5a',(i,),served+lsum(V('z',i,k) for k in K),1,True)
        if i not in Nd:
            row('5b',(i,),served,1,True)
        row('7a',(i,),lsum(O('hat_y',i,k) for k in K),1)
        row('7b_source_supported_customer_arrival_scope',(i,),lsum(I('hat_y',i,k) for k in K),1)
    for k in K:
        for suffix,node,operator in [('departure',0,O),('return',n+1,I)]:
            row('2a_'+suffix,(k,),operator('x',node,k)+operator('y',node,k),1,True)
            row('2b_'+suffix,(k,),operator('x',node,k)+operator('hat_y',node,k),1,True)
        for i in Nc:
            row('3a',(i,k),I('x',i,k)+I('y',i,k),O('x',i,k)+O('y',i,k),True)
            row('3b',(i,k),I('x',i,k)+I('hat_y',i,k),O('x',i,k)+O('hat_y',i,k),True)
            row('6a',(i,k),O('hat_y',i,k)-V('z',i,k),O('y',i,k))
            row('6b',(i,k),I('hat_y',i,k)-V('z',i,k),I('y',i,k))
        for i in Nd:
            row('4',(i,k),2*V('z',i,k),I('hat_y',i,k)+O('hat_y',i,k))
        row('8',(k,),lsum(I('x',i,k)+I('y',i,k) for i in Nc)+lsum(V('z',i,k) for i in Nd),n*V('u',k))
        row('10',(k,),lsum(p['demand'][i]*(I('x',i,k)+I('y',i,k)) for i in Nc)+lsum(p['demand'][i]*V('z',i,k) for i in Nd),p['W'])
        for i in Ns:
            row('12a',(i,k),V('e',i,k),B*(2-O('y',i,k)-HOUT(i,k)))
        for i,j in A:
            h=V('hat_y',i,j,k)
            if j in Nd:
                radius=M*(2-h-V('z',j,k))
                band('11a',(i,j,k),V('w',j,k),V('w',i,k)-p['demand'][j],radius)
                band('12b',(i,j,k),V('e',j,k),V('e',i,k)+td[i,j]+ds[j],radius)
            if i in Nd:
                row('11b',(i,j,k),V('w',i,k),M*(2-I('y',j,k)-h))
                row('12c',(i,j,k),V('e',i,k)+td[i,j]-M*(2-h-I('y',j,k)),B)
    need(len(model.rows)==p['expected_counts']['first_stage_constraints'],'matrix.count','first stage')
    for q in Q:
        before=len(model.rows)
        for i in Nc:
            ph,a,b,dm,dp=(V(f,i,q) for f in ('phi','alpha','beta','delta_minus','delta_plus'))
            lo,hi=p['lower'][i],p['upper'][i]
            row('19a',(i,q),ph-lo,M*(1-a))
            row('19b',(i,q),dm,M*a)
            row('19c_lower',(i,q),lo-ph,dm)
            row('19c_upper',(i,q),dm,lo-ph+M*(1-a))
            row('19d',(i,q),hi-ph,M*(1-b))
            row('19e',(i,q),dp,M*b)
            row('19f_lower',(i,q),ph-hi,dp)
            row('19f_upper',(i,q),dp,ph-hi+M*(1-b))
            row('19g',(i,q),a+b,1)
        for k in K:
            for i,j in A:
                h=V('hat_y',i,j,k)
                ph,ready=V('phi',i,q),V('bar_tau',i,k,q)
                if i in Nd:
                    band('14',(i,j,k,q),V('hat_tau',j,k,q),ph+ds[i]+td[i,j],M*(2-h-V('z',i,k)))
                if j in Nd:
                    band('15a',(i,j,k,q),V('hat_tau',j,k,q),ready+p['retrieval']+p['launch']+td[i,j],M*(3-O('y',i,k)-h-HIN(i,k)))
                    band('15b',(i,j,k,q),V('hat_tau',j,k,q),ph+s[i]+p['launch']+td[i,j],M*(2-O('y',i,k)-h+HIN(i,k)))
                extra=p['launch']*HOUT(i,k)+V('omega',i,k,q)+tt[i,j,q]
                used=V('x',i,j,k)+V('y',i,j,k)
                band('16a',(i,j,k,q),V('tau',j,k,q),ready+p['retrieval']+extra,M*(2-used-HIN(i,k)))
                band('16b',(i,j,k,q),V('tau',j,k,q),ph+s[i]+extra,M*(1-used+HIN(i,k)))
            for i in Nd:
                band('17a',(i,k,q),V('phi',i,q),V('hat_tau',i,k,q),M*(1-V('z',i,k)))
            for i in Nc:
                t,h,r,g=(V(f,i,k,q) for f in ('tau','hat_tau','bar_tau','gamma'))
                band('17b',(i,k,q),V('phi',i,q),t,M*(1-I('x',i,k)-I('y',i,k)))
                row('20a',(i,k,q),h-t-s[i],M*(1-g))
                row('20b_lower',(i,k,q),h,r)
                row('20b_upper',(i,k,q),r,h+M*g)
                row('20c_lower',(i,k,q),t+s[i],r)
                row('20c_upper',(i,k,q),r,t+s[i]+M*(1-g))
            row('18a',(k,q),V('hat_tau',n+1,k,q)-p['depot_end']-M*(1-lsum(V('hat_y',i,n+1,k) for i in Nd)),V('delta',k,q))
            row('18b',(k,q),V('tau',n+1,k,q)-p['depot_end']-M*(1-lsum(V('x',i,n+1,k)+V('y',i,n+1,k) for i in Nc)),V('delta',k,q))
        need(len(model.rows)-before==p['expected_counts']['constraints_per_scenario'],'matrix.count','scenario')
    obj=lsum(p['c']*p['truck_distance'][i,j]*(V('x',i,j,k)+V('y',i,j,k)) for i,j in A for k in K)
    obj+=lsum(p['chat']*td[i,j]*V('hat_y',i,j,k) for i,j in A for k in K)
    obj+=lsum(p['chat']*ds[i]*V('z',i,k) for i in Nd for k in K)
    obj+=lsum(p['c0']*V('u',k) for k in K)
    obj+=lsum(p['ce']/p['S']*V('delta_minus',i,q)+p['cl']/p['S']*V('delta_plus',i,q) for i in Nc for q in Q)
    obj+=lsum(p['ck'][k]/p['S']*V('delta',k,q) for k in K for q in Q)
    model.setObjective(obj,1)
    need(len(model.columns)==p['expected_counts']['variables'] and len(model.rows)==p['expected_counts']['constraints'],'matrix.count','total')
    return model

def evaluate(model,values):
    need(set(values)==set(model.columns),'witness.domain','complete domain required')
    families={}
    failed=[]
    maximum=0.0
    def check(name,activity,rhs,equality=False,strict=False):
        nonlocal maximum
        number(activity,'row activity'); number(rhs,'row RHS')
        residual=abs(activity-rhs) if equality else max(0.0,activity-rhs)
        tolerance=0 if strict else 1e-8+1e-10*max(1,abs(activity),abs(rhs))
        slack=-abs(activity-rhs) if equality else rhs-activity
        fam=name.split('[')[0]
        item=families.setdefault(fam,{'count':0,'violated_count':0,'active_count':0,'maximum_violation':0.0,'minimum_slack':slack})
        item['count']+=1
        item['violated_count']+=int(residual>tolerance)
        item['active_count']+=int(abs(activity-rhs)<=tolerance)
        item['maximum_violation']=max(item['maximum_violation'],residual)
        item['minimum_slack']=min(item['minimum_slack'],slack)
        maximum=max(maximum,residual)
        if residual>tolerance:
            failed.append({'row':name,'activity':activity,'rhs':rhs,'violation':residual,'tolerance':tolerance})
    for key,(kind,lo,hi) in model.columns.items():
        value=number(values[key],'witness')
        suffix='['+','.join(map(str,key[1:]))+']'
        check('domain.'+key[0]+'.lower'+suffix,lo,value,strict=kind in ('B','I'))
        if hi is not None:
            check('domain.'+key[0]+'.upper'+suffix,value,hi,strict=kind in ('B','I'))
        if kind in ('B','I'):
            check('domain.'+key[0]+'.integer'+suffix,value,round(value),True,True)
    for name,(sense,terms,rhs) in model.rows.items():
        activity=math.fsum(a*values[k] for k,a in terms.items())
        check(name,activity,rhs,sense=='=')
    objective=math.fsum(a*values[k] for k,a in model.objective.terms.items())+model.objective.constant
    number(objective,'objective')
    return {'explicit_rows_evaluated':len(model.rows),'variable_components_checked':len(model.columns),
      'domain_rows_evaluated':sum(v['count'] for k,v in families.items() if k.startswith('domain.')),
      'maximum_violation':maximum,'violated_count':len(failed),'violated_families':sorted({x['row'].split('[')[0] for x in failed}),
      'first_violations':failed[:30],'by_family':families,'objective':objective,
      'absolute_tolerance':1e-8,'relative_tolerance':1e-10,'integrality_tolerance':0}


def unpack(data,checker,variables):
    lookup={"pair_index":data["vehicle_pairs"],"scenario_index":data["scenarios"]}
    vals={}
    for family,items in variables.items():
        for r in items:
            key=(family,*(lookup[t].index(i) if t in lookup else i for t,i in zip(checker.AXES[family],r["indices"],strict=True)))
            if key in vals or not math.isfinite(r["value"]):raise ValueError("Duplicate/nonfinite assignment")
            vals[key]=r["value"]
    return vals
