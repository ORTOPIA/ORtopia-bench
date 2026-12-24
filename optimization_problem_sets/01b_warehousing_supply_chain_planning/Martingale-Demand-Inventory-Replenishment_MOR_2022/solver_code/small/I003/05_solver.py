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
    if not 1 <= T <= 7:
        raise ValueError('Explicit contingent-policy LP supports horizons 1 through 7')
    source=ExactSource(T,U,b)
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0)
        env.start()
        with gp.Model('martingale_inventory_extreme_laws',env=env) as model:
            model.Params.Threads=1
            model.Params.TimeLimit=time_limit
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


def main():
    p=argparse.ArgumentParser();p.add_argument('--instance',type=Path,required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--time-limit',type=float,default=3600);p.add_argument('--max-horizon',type=int,default=256);a=p.parse_args()
    raw=a.instance.read_bytes();data=json.loads(raw)
    try:result=solve(data,time_limit=a.time_limit,max_horizon=a.max_horizon)
    except ResourceLimit as e:result=resource_limit_result(e)
    if result['status']=='EXACT_OPTIMAL' and data.get('metadata',{}).get('finite_model')=='theorem7_extreme_law_lp':
        result['finite_model']=solve_extreme_law_lp(data,result,a.time_limit)
        result['gurobi_native_calls']=1
        result['solver_backend']='source_theorems_3_7_and_exact_support_extensive_lp'
    result['execution_binding']={'raw_input_sha256':hashlib.sha256(raw).hexdigest(),'backend_source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    a.output.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    return 0 if result['status']=='EXACT_OPTIMAL' else 2
if __name__=='__main__':raise SystemExit(main())
