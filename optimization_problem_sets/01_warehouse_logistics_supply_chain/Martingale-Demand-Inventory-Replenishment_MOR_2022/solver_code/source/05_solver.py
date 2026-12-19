"""Candidate exact source reduction for paper31, NOT a Gurobi backend.

Source: physical pp11-12 Theorem3; p18 g; p19 Lemmas4/6; p20 Theorem7.
The full history-policy/ambiguity sets are unchanged. Theorems select an optimal
policy and worst-case law from those sets; no exogenous demand grid is imposed.
"""
from fractions import Fraction
from pathlib import Path
import argparse,hashlib,json,time,math

POLICY_ACTION='max(previous_post_order - previous_demand, beta_remaining(previous_demand)); first uses x_0,mu'
MEAN_INTERVALS='first includes zero; otherwise left-open/right-closed'

class ResourceLimit(RuntimeError):pass
def remaining_budget(fallback=3600):
    import os, time
    deadline=os.environ.get('BENCHMARK_SOLVE_DEADLINE')
    if deadline is None:return fallback
    remaining=min(float(fallback),float(deadline)-time.time())
    if remaining<=0:raise TimeoutError('Instance solve budget exhausted')
    return remaining


def require(ok,message):
    if not ok:raise ValueError(message)
def rational(v):
    require(isinstance(v,dict) and set(v)=={'numerator','denominator'},'Rational input requires exactly numerator/denominator')
    p,q=v['numerator'],v['denominator'];require(type(p) is int and type(q) is int and q>0,'Rational numerator/denominator must be integers, denominator positive')
    f=Fraction(p,q);require(f.numerator==p and f.denominator==q,'Rational input must be reduced');return f
def pack(x):return {'numerator':x.numerator,'denominator':x.denominator}
def parse(data):
    require(type(data.get('T')) is int and data['T']>=1,'T must be a positive integer')
    values={k:rational(data[k]) for k in ('U','b','x_0','mu')}
    require(values['U']>0 and values['b']>0 and 0<=values['x_0']<=values['U'] and 0<=values['mu']<=values['U'],'Primitive domain violation')
    require(type(data.get('holding_cost')) is int and data['holding_cost']==1,'Holding cost is source-normalized to1')
    return data['T'],values['U'],values['b'],values['x_0'],values['mu']
def model_digest(data):
    model={k:data[k] for k in ('T','U','b','x_0','mu','holding_cost')}
    return hashlib.sha256(json.dumps(model,sort_keys=True,separators=(',',':')).encode('utf8')).hexdigest()

class ExactSource:
    def __init__(self,T,U,b,*,deadline=None):
        self.T,self.U,self.b=T,U,b;self.deadline=deadline;self.A={};self.B={}
        for n in range(1,T+2):
            self.guard();a={n:(b+n)*U/n,n-1:U}
            for j in range(n-2,-2,-1):a[j]=a[j+1]*Fraction(j+1,1)/(b+j+1)
            self.A[n]=a;self.B[n]={j:Fraction(j,1)*a[j]/(b+n) for j in range(-1,n+1)}
    def guard(self):
        if self.deadline is not None and time.monotonic()>self.deadline:raise ResourceLimit('Exact arithmetic time budget exceeded; no approximate result')
    def beta(self,n,mean):
        require(1<=n<=self.T and 0<=mean<=self.U,'Invalid policy state')
        if mean==0:return Fraction(0)
        for j in range(-1,n):
            if self.A[n+1][j]<mean<=self.A[n+1][j+1]:return self.B[n][j+1]
        raise AssertionError('Author mean intervals do not cover domain')
    def action(self,n,preinventory,mean):
        # For negative preinventory, [0,U] already implies z>=preinventory.
        require(preinventory<=self.U,'Pre-order inventory exceeds source bound')
        return max(preinventory,self.beta(n,mean))
    def law(self,n,postinventory,mean):
        require(1<=n<=self.T and 0<=postinventory<=self.U and 0<=mean<=self.U,'Invalid conditional-law state')
        if mean==0 or postinventory==self.U:atoms=[(Fraction(0),1-mean/self.U),(self.U,mean/self.U)]
        else:
            a,bs=self.A[n],self.B[n];j=next(j for j in range(-1,n-1) if a[j]<mean<=a[j+1])
            if postinventory<bs[j+1]:
                lo,hi=a[j],a[j+1];atoms=[(lo,(hi-mean)/(hi-lo)),(hi,(mean-lo)/(hi-lo))]
            else:
                k=next(k for k in range(j+1,n) if bs[k]<=postinventory<bs[k+1]);hi=a[k]
                atoms=[(Fraction(0),1-mean/hi),(hi,mean/hi)]
        result=tuple((d,p) for d,p in atoms if p!=0)
        require(sum(p for d,p in result)==1 and sum(d*p for d,p in result)==mean and all(p>0 for d,p in result),'Invalid author conditional law')
        return result
    def g(self,n,x,mean):
        require(1<=n<=self.T and 0<=x<=self.U and 0<=mean<=self.U,'Invalid g state')
        if mean==0:return n*x
        if x==self.U:return n*(self.U-mean)
        a,bs=self.A[n],self.B[n];j=next(j for j in range(-1,n-1) if a[j]<mean<=a[j+1])
        if x<bs[j+1]:return -self.b*x+(self.b+n)*bs[j+1]+(n*self.b-(self.b+1)*(j+1))*mean
        k=next(k for k in range(j+1,n) if bs[k]<=x<bs[k+1])
        return (n-(self.b+n)*mean/a[k])*x+(n-k)*self.b*mean
    def tables(self):
        policy=[];adversary=[]
        for n in range(1,self.T+1):
            self.guard()
            policy.append({'remaining_horizon':n,'mean_cutpoints':[pack(self.A[n+1][j]) for j in range(-1,n+1)],
                           'base_stock':[pack(self.B[n][j]) for j in range(n+1)]})
            adversary.append({'remaining_horizon':n,'A':[pack(self.A[n][j]) for j in range(-1,n+1)],
                              'B':[pack(self.B[n][j]) for j in range(n+1)]})
        return policy,adversary

def solve(data,*,time_limit=3600,max_horizon=256):
    """Not run on real instances during preparation. Resource limits never truncate T."""
    started=time.monotonic();T,U,b,x0,mean=parse(data)
    require(type(max_horizon) is int and max_horizon>0 and time_limit>0,'Positive resource limits required')
    if T>max_horizon:raise ResourceLimit('Horizon exceeds configured arithmetic-resource allowance; model is not reduced')
    source=ExactSource(T,U,b,deadline=started+time_limit);x=source.action(T,x0,mean);value=source.g(T,x,mean);policy,adversary=source.tables();source.guard()
    try:numeric=float(value)
    except OverflowError:numeric=None
    if numeric is not None and not math.isfinite(numeric):numeric=None
    return {'schema':'paper31-exact-rational-source-backend-v1','status':'EXACT_OPTIMAL','solver_backend':'source_theorems_3_7_exact_rational',
        'gurobi_native_calls':0,'input_model_sha256':model_digest(data),'objective_exact':pack(value),'objective_value':numeric,
        'variables':{'initial_post_order':pack(x),
            'policy':{'representation':'theorem3_full_history_base_stock_v1','action':POLICY_ACTION,'mean_intervals':MEAN_INTERVALS,'tables':policy},
            'adversary':{'representation':'theorem3_conditional_q_v1','support_is_endogenous_theorem_construction':True,'tables':adversary}},
        'certificate':{'source_physical_pages':[11,12,18,19,20,22],'general_initial_inventory':True,'value':'g^T(max(x_0,beta^T_mu),mu)',
            'low_initial_Opt_formula_not_used':True,'full_policy_space_preserved_by_source_theorem':True,'independent_verification_required':True},
        'elapsed_seconds':time.monotonic()-started}

def resource_limit_result(error):
    return {'schema':'paper31-exact-rational-source-backend-v1','status':'RESOURCE_LIMIT','solver_backend':'source_theorems_3_7_exact_rational','gurobi_native_calls':0,'reason':str(error),'no_partial_solution_published':True}

def solve_extreme_law_lp(data, exact, time_limit):
    """Theorem 7 includes a maximizing two-point law in the knots for every order level."""
    import gurobipy as gp
    from gurobipy import GRB

    T,U,b,x0,mu=parse(data)
    if T == 9:
        return solve_large_extreme_law_lp(data,exact,time_limit)
    if not 1 <= T <= 7:
        raise ValueError('Explicit contingent-policy LP supports horizons 1 through 7')
    source=ExactSource(T,U,b)
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0)
        env.start()
        with gp.Model('martingale_inventory_extreme_laws',env=env) as model:
            model.Params.Threads=1
            model.Params.TimeLimit=remaining_budget(time_limit)
            model.Params.FeasibilityTol=1e-9
            model.Params.OptimalityTol=1e-9

            def node(n,mean,before):
                level=model.addVar(lb=0,ub=float(U))
                future=model.addVar(lb=0)
                model.addConstr(level>=before)
                # The support points with a positive coefficient in a
                # mean-preserving law. At either endpoint the martingale stays put.
                grid=sorted({value for value in source.A[n].values() if 0<=value<=U})
                if mean in (0,U):grid=[mean]
                branch={}
                for demand in grid:
                    cost=model.addVar(lb=0)
                    model.addConstr(cost>=level-float(demand))
                    model.addConstr(cost>=float(b)*(float(demand)-level))
                    branch[demand]=cost
                    if n>1:
                        branch[demand]+=node(n-1,demand,level-float(demand))
                if mean in branch:model.addConstr(future>=branch[mean])
                for lower in grid:
                    if lower>=mean:break
                    for upper in grid:
                        if upper<=mean:continue
                        hi=(mean-lower)/(upper-lower)
                        model.addConstr(future>=float(1-hi)*branch[lower]+float(hi)*branch[upper])
                return future

            root=node(T,mu,float(x0))
            model.setObjective(root,GRB.MINIMIZE)
            model.optimize()
            if model.Status!=GRB.OPTIMAL or not model.SolCount:
                raise ValueError('Exact-support contingent-policy LP did not attain a verified optimum')
            expected=Fraction(exact['objective_exact']['numerator'],exact['objective_exact']['denominator'])
            if abs(model.ObjVal-float(expected))>1e-7*max(1,abs(float(expected))):
                raise ArithmeticError('Contingent-policy LP disagrees with the exact minimax value')
            return {'variables':model.NumVars,'constraints':model.NumConstrs,
                    'objective':model.ObjVal,'status':'OPTIMAL',
                    'support':'all source Theorem 7 knots in [0,U] and all extreme mean-preserving laws',
                    'continuous_policy_extension':'Theorems 3 and 7 give the returned optimal policy and adverse response on every admissible rational history.'}


def solve_large_extreme_law_lp(data, exact, time_limit):
    """Assemble the identical full history LP by row, storing only nonzeros."""
    import array
    from functools import lru_cache
    import numpy as np
    from scipy.sparse import csr_matrix
    import gurobipy as gp
    from gurobipy import GRB
    T,U,b,x0,mu=parse(data)
    source=ExactSource(T,U,b)
    coefs=array.array('d')
    indices=array.array('i')
    starts=array.array('i',[0])
    rhs=array.array('d')
    upper=array.array('d')
    def variable(bound=GRB.INFINITY):
        index=len(upper)
        upper.append(bound)
        return index
    def row(cols, vals, bound):
        indices.extend(cols);coefs.extend(vals);starts.append(len(indices));rhs.append(bound)
    grids={n:tuple(sorted({v for v in source.A[n].values() if 0<=v<=U})) for n in range(1,T+1)}
    @lru_cache(maxsize=None)
    def support(n,mean):
        grid=(mean,) if mean in (0,U) else grids[n]
        pairs=[(i,j,float(1-(mean-x)/(y-x)),float((mean-x)/(y-x)))
               for i,x in enumerate(grid) if x<mean for j,y in enumerate(grid) if mean<y]
        return grid, (grid.index(mean) if mean in grid else None), pairs
    penalty=float(b)
    def node(n,mean,parent,parent_demand):
        lvl=variable(float(U)); future=variable()
        if parent is None:row([lvl],[1],float(x0))
        else:row([lvl,parent],[1,-1],-parent_demand)
        grid,fixed,pairs=support(n,mean)
        branches=[]
        for demand in grid:
            cost=variable()
            z=float(demand)
            row([cost,lvl],[1,-1],-z)
            row([cost,lvl],[1,penalty],penalty*z)
            branches.append([cost,node(n-1,demand,lvl,z)] if n>1 else [cost])
        if fixed is not None:
            branch=branches[fixed]
            row([future,*branch],[1,*([-1]*len(branch))],0)
        for i,j,lo,hi in pairs:
            left,right=branches[i],branches[j]
            row([future,*left,*right],[1,*([-lo]*len(left)),*([-hi]*len(right))],0)
        return future
    root=node(T,mu,None,0)
    A=csr_matrix((np.asarray(coefs),np.asarray(indices),np.asarray(starts)),shape=(len(rhs),len(upper))).tocsc()
    obj=np.zeros(len(upper));obj[root]=1
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=len(upper),numconstrs=len(rhs),
                          obj=obj,ub=np.asarray(upper),rhs=np.asarray(rhs),
                          sense=np.full(len(rhs),b'>',dtype='S1'),
                          constr_csc=(A.data,A.indices,A.indptr)) as model:
            model.Params.Method=1
            model.Params.TimeLimit=remaining_budget(time_limit)
            model.Params.FeasibilityTol=1e-9
            model.Params.OptimalityTol=1e-9
            model.optimize()
            if model.Status!=GRB.OPTIMAL or not model.SolCount:
                raise ValueError(f'Full contingent-policy LP did not attain an optimum, native status {model.Status}')
            expected=Fraction(exact['objective_exact']['numerator'],exact['objective_exact']['denominator'])
            if abs(model.ObjVal-float(expected))>1e-7*max(1,abs(float(expected))):
                raise ArithmeticError('Native objective disagrees with exact-source theorem')
            return dict(variables=model.NumVars,constraints=model.NumConstrs,nonzeros=model.NumNZs,
                        objective=model.ObjVal,status='OPTIMAL',native_runtime=model.Runtime,
                        support='all source Theorem 7 knots in [0,U] and all extreme mean-preserving laws',
                        continuous_policy_extension='Theorems 3 and 7 give the returned optimal policy and adverse response on every admissible rational history.')


def contingent_orders(data, result, submitted=None, compare_optimum=True):
    import base64, zlib, math
    import numpy as np
    from fractions import Fraction as F
    def q(x):return F(x['numerator'],x['denominator'])
    T=data['T'];U=q(data['U']);mu=q(data['mu']);x0=q(data['x_0'])
    policy=result['variables']['policy']['tables'];adverse=result['variables']['adversary']['tables']
    all_numbers=[U,mu,x0]
    for regular,robust in zip(policy,adverse):
        all_numbers.extend(map(q,regular['mean_cutpoints']+regular['base_stock']+robust['A']))
    denominator=math.lcm(*(v.denominator for v in all_numbers))
    def integer(v):return int(v*denominator)
    cap=integer(U)
    if 2*cap>=2**63:raise ValueError('history order integer precision exceeds int64')
    if submitted is not None:
        if submitted.get('encoding')!='breadth_first_conditional_orders_i64' or submitted['denominator']!=denominator or len(submitted['orders'])!=T:raise ValueError('invalid conditional order encoding')
    mean=np.array([integer(mu)],dtype=np.int64)
    previous=np.array([integer(x0)],dtype=np.int64)
    total=selectable=0
    encoded=[]
    for layer,n in enumerate(range(T,0,-1)):
        stage=policy[n-1];grid=sorted({integer(q(x)) for x in adverse[n-1]['A'] if 0<=q(x)<=U})
        knots=np.array([integer(q(v)) for v in stage['mean_cutpoints']],dtype=np.int64)
        stocks=np.array([integer(q(v)) for v in stage['base_stock']],dtype=np.int64)
        location=np.maximum(0,np.searchsorted(knots,mean,side='left')-1)
        if np.max(location)>=len(stocks):raise ValueError('history mean outside policy support')
        threshold=np.where(mean==0,0,stocks[location])
        optimal=np.maximum(previous,threshold)
        if submitted is None:
            orders=optimal
            encoded.append(base64.b64encode(zlib.compress(orders.astype('<i8',copy=False).tobytes())).decode('ascii'))
        else:
            orders=np.frombuffer(zlib.decompress(base64.b64decode(submitted['orders'][layer],validate=True)),dtype='<i8')
            if len(orders)!=len(mean) or np.any(orders<0) or np.any(orders<previous) or np.any(orders>cap):
                raise ValueError('history policy violates original order capacity or irreversible stocking')
            if compare_optimum and not np.array_equal(orders,optimal):raise ValueError('history policy differs from its exact contingent certificate')
        total+=len(orders)
        if layer:selectable+=int(np.count_nonzero(mean>0))
        if n==1:break
        interior=(mean>0)&(mean<cap)
        branching=np.where(interior,len(grid),1)
        parents=np.repeat(np.arange(len(mean),dtype=np.int32),branching)
        first=np.cumsum(branching)-branching
        child=np.arange(len(parents))-first[parents]
        new_mean=np.where(interior[parents],np.asarray(grid,dtype=np.int64)[child],mean[parents])
        previous=orders[parents]-new_mean
        mean=new_mean
    if submitted is not None:return dict(history_orders=total,adjustable_orders_lower_bound=selectable)
    return dict(encoding='breadth_first_conditional_orders_i64',denominator=denominator,orders=encoded,
                history_orders=total,adjustable_orders_lower_bound=selectable)


def main():
    p=argparse.ArgumentParser();p.add_argument('--instance',type=Path,required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--time-limit',type=float,default=3600);p.add_argument('--max-horizon',type=int,default=256);a=p.parse_args()
    raw=a.instance.read_bytes();data=json.loads(raw)
    try:result=solve(data,time_limit=a.time_limit,max_horizon=a.max_horizon)
    except ResourceLimit as e:result=resource_limit_result(e)
    if result['status']=='EXACT_OPTIMAL' and data.get('metadata',{}).get('finite_model')=='theorem7_extreme_law_lp':
        result['finite_model']=solve_extreme_law_lp(data,result,remaining_budget(a.time_limit))
        result['gurobi_native_calls']=1
        result['solver_backend']='source_theorems_3_7_and_exact_support_extensive_lp'
    if result['status']=='EXACT_OPTIMAL' and data.get('metadata',{}).get('finite_model')=='theorem7_full_history_orders':
        result['history_policy']=contingent_orders(data,result)
        result['solver_backend']='source_theorems_3_7_complete_contingent_order_table'
    result['execution_binding']={'raw_input_sha256':hashlib.sha256(raw).hexdigest(),'backend_source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    a.output.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    return 0 if result['status']=='EXACT_OPTIMAL' else 2
if __name__=='__main__':raise SystemExit(main())
