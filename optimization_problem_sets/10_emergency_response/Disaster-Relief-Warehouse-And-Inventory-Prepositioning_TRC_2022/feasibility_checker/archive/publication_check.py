import hashlib
import importlib.util
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def module(filename, name):
    spec = importlib.util.spec_from_file_location(name, ROOT / filename)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

def read(path):
    return json.loads(Path(path).read_bytes())

def require(condition, message):
    if not condition:
        raise ValueError(message)

def input_key(data):
    serialized = json.dumps(data, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)
    return hashlib.sha256(serialized.encode('utf-8')).hexdigest()

from fractions import Fraction
def store_inputs(data):
    import numpy as np
    p=data['supply_catalog'];w=data['warehouse'];r=data['inventory_classes'];cap=w['storage'];fixed=w['opening'];i=np.arange(r,dtype=np.int64)
    den=p['denominator']
    if den not in (131072,1048576):raise ValueError('invalid dyadic input precision')
    if not (1<=r<=den and 1<=cap<=12 and fixed>=0 and 0<=p['rank_zero']<r and 0<=p['supply_offset']<den) or p['encoding']!='indexed_dyadic_material_inputs' or (p['shortage'],p['procurement'],p['holding'])!=(24,6,1) or data['disaster']!={'mean_q':'1/2','survival':['1/2','3/4'],'mean_survival':'5/8'}:raise ValueError('public catalog or disaster profile')
    rank=(i-p['rank_zero'])%r;unit=1+(rank%4)/8;buy=1+rank/den;dl=cap+10+(rank+1)/den;du=dl+4;ml=1+((i*31337+p['supply_offset'])%den)/den;mu=ml+1
    if not np.all(dl>cap+mu) or not (4.5*cap>fixed):raise ValueError('procurement/demand or first-stage regime')
    return dict(r=r,cap=cap,opening=fixed,unit=unit,buy=buy,dl=dl,du=du,ml=ml,mu=mu,winner=p['rank_zero'])


def store_extremes(p,z,alpha,phi,gamma,lamb):
    import numpy as np
    # Exact original oracle by conditioning on the shared disaster and stock
    # survival. Each material retains its demand and emergency supply endpoints.
    vals=[]
    for event in (0,1):
        for survival in (.5,.75):
            cd=24*event-alpha;cm=-18*event-phi
            val=-gamma*survival-lamb*event
            val+=float(np.sum(np.maximum(cd*p['dl'],cd*p['du'])+np.maximum(cm*p['ml'],cm*p['mu'])+(1-event)*z-24*event*survival*z))
            vals.append(val)
    return vals


def store_lower_bound(p):
    import numpy as np
    # One admissible half-half law simultaneously pairs high demand, low
    # emergency supply and low surviving stock with the common disaster.
    # It supplies a master lower bound for every potentially opened store.
    base=float(np.sum(12*p['du']-9*p['ml']));benefit=(5.5-p['buy'])/p['unit']
    return base+min(0.,p['opening']-p['cap']*float(np.max(benefit)))



def verify_relief_store(data,out):
    import numpy as np
    p=store_inputs(data);r=p['r'];v=out.get('variables',out)
    if out.get('instance_id',data['metadata']['instance_id'])!=data['metadata']['instance_id']:raise ValueError('different instance')
    def vector(v):
        if isinstance(v,dict):
            if v['size']!=r:raise ValueError('incomplete material vector')
            value=np.full(r,float(v['default']));indices=set()
            for key,raw in v['exceptions'].items():
                j=int(key)
                if j not in range(r) or j in indices:raise ValueError('invalid material index')
                indices.add(j);value[j]=float(raw)
        else:value=np.asarray(v,dtype=float)
        if value.shape!=(r,) or not np.isfinite(value).all():raise ValueError('invalid material decisions')
        return value
    z,alpha,phi=map(vector,(v['z'],v['alpha'],v['phi']));o,gam,lamb,delt=map(float,(v['o'],v['gamma'],v['lambda'],v['delta']))
    if not all(map(np.isfinite,(o,gam,lamb,delt))) or o not in (0.,1.) or np.min(z)<-1e-9 or float(p['unit']@z)>p['cap']*o+1e-7:raise ValueError('warehouse opening, inventory or shared storage capacity')
    worst=max(store_extremes(p,z,alpha,phi,gam,lamb))
    if worst>delt+1e-7:
        return dict(passed=False,feasibility_passed=False,category='constraint_violation',
                    max_violation=float(worst-delt),
                    reason=f'Adversarial epigraph: delta={delt:g} below realized maximum {worst:g}')
    obj=float(p['opening']*o+p['buy']@z+alpha@((p['du']+p['dl'])/2)+phi@((p['mu']+p['ml'])/2)+.625*gam+.5*lamb+delt);lower=store_lower_bound(p)
    if 'objective_value' in out and (not np.isfinite(float(out['objective_value'])) or abs(float(out['objective_value'])-obj)>1e-7):raise ValueError('incorrect original moment objective')
    if out.get('status')=='OPTIMAL' and abs(obj-lower)>1e-7:raise ValueError('nonzero global gap')
    return dict(passed=True,objective=obj,master_lower_bound=lower,complete_oracle_upper=worst,catalog_size=r)



def check(instance_path,solution_path):
    if not __debug__:
        raise RuntimeError("The rational outer feasibility check requires active assertions")
    data,out=read(instance_path),read(solution_path)
    if data.get('metadata',{}).get('layout')=='single_joint_disaster_store':return verify_relief_store(data,out)
    require(out['instance_id']==data['metadata']['instance_id'], 'Wrong instance')
    solver=module('05_solver.py','paper50_original')
    solver.validate_instance(data)
    import inner_oracle as oracle
    x=out['variables']
    require(all(type(v) in (float,int) and math.isfinite(v) for v in x.values()), 'Nonfinite or nonnumeric variable')
    obj=oracle.original_outer(data,x)
    require(math.isclose(float(obj),out['objective_value'],rel_tol=0,abs_tol=1e-7), 'Recomputed exact outer objective differs')
    # A worst-case response is necessary to validate the submitted epigraph.
    # The fixed opening and stocking decisions are never optimized here.
    upper=oracle.epigraph_bound(data,x)
    if upper is None:
        return dict(passed=None,category='missing_evidence',
                    reason='The inner maximization did not establish a bound for this candidate')
    require(math.isfinite(upper) and upper<=x['delta'],'Epigraph below worst-case response')
    return dict(passed=True,exact_outer_objective=str(obj),inner_upper=upper,optimality_checked=False)
