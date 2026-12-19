"""Independent pure-data verifier for the disclosed Theorem3 certificate family.

Does not import the backend or optimize with a solver. It independently builds
source coefficients by products, checks the full symbolic policy/law tables,
checks piecewise-linear minimum inequalities, and forward-sums original period
costs under the conditional martingale law. Source Theorem7 supplies the global
worst-case reduction; this verifier does not claim to re-prove that theorem.
"""
from fractions import Fraction
from pathlib import Path
from collections import defaultdict
import argparse,hashlib,json,math,time

def need(ok,message):
    if not ok:raise ValueError(message)
def rat(v):
    need(type(v) is dict and set(v)=={'numerator','denominator'},'Expected exact rational object')
    n,d=v['numerator'],v['denominator'];need(type(n) is int and type(d) is int and d>0,'Invalid exact rational components')
    q=Fraction(n,d);need((q.numerator,q.denominator)==(n,d),'Unreduced rational object');return q
def out(q):return {'numerator':q.numerator,'denominator':q.denominator}

def check(data,result,*,max_horizon=256,max_state_visits=100000,time_limit=3600):
    try:return _check(data,result,max_horizon,max_state_visits,time.monotonic()+time_limit)
    except (ValueError,KeyError,TypeError,StopIteration,OverflowError) as e:return {'passed':False,'error':str(e),'optimizer_calls':0,'gurobi_calls':0}

def _check(data,result,max_horizon,max_state_visits,deadline):
    T=data['T'];need(type(T) is int and T>=1,'Invalid T');need(T<=max_horizon,'Verification resource horizon exceeded; not a model restriction')
    U,b,x0,mu=(rat(data[k]) for k in ('U','b','x_0','mu'));need(U>0 and b>0 and 0<=x0<=U and 0<=mu<=U,'Primitive domain violation')
    need(type(data['holding_cost']) is int and data['holding_cost']==1,'Holding cost must be1')
    expected_digest=hashlib.sha256(json.dumps({k:data[k] for k in ('T','U','b','x_0','mu','holding_cost')},sort_keys=True,separators=(',',':')).encode('utf8')).hexdigest()
    need(result['schema']=='paper31-exact-rational-source-backend-v1' and result['input_model_sha256']==expected_digest,'Wrong mathematical instance identity')
    # Status/passed fields are deliberately not used as mathematical evidence.
    variables=result['variables'];policy=variables['policy'];adversary=variables['adversary']
    need(policy['representation']=='theorem3_full_history_base_stock_v1' and adversary['representation']=='theorem3_conditional_q_v1','Unsupported policy proof representation')
    need(policy['action']=='max(previous_post_order - previous_demand, beta_remaining(previous_demand)); first uses x_0,mu','Contradictory policy action description')
    need(policy['mean_intervals']=='first includes zero; otherwise left-open/right-closed','Contradictory policy interval description')
    ptable=policy['tables'];qtable=adversary['tables'];need(len(ptable)==len(qtable)==T,'Missing or extra remaining-horizon table')
    A={};B={};cuts={};stocks={}
    for n in range(1,T+2):
        need(time.monotonic()<=deadline,'Verification time allowance exceeded')
        a={}
        for j in range(-1,n):
            value=U
            for k in range(j+1,n):value*=Fraction(k,1)/(b+k)
            a[j]=value
        a[n]=(b+n)*U/n;A[n]=a;B[n]={j:Fraction(j,1)*a[j]/(b+n) for j in range(-1,n+1)}
    for n in range(1,T+1):
        p,q=ptable[n-1],qtable[n-1];need(type(p['remaining_horizon']) is int and p['remaining_horizon']==n and type(q['remaining_horizon']) is int and q['remaining_horizon']==n,'Duplicated or reordered horizon')
        cuts[n]=[rat(v) for v in p['mean_cutpoints']];stocks[n]=[rat(v) for v in p['base_stock']]
        need(cuts[n]==[A[n+1][j] for j in range(-1,n+1)] and stocks[n]==[B[n][j] for j in range(n+1)],'Full-domain policy coefficient differs from source')
        need([rat(v) for v in q['A']]==[A[n][j] for j in range(-1,n+1)] and [rat(v) for v in q['B']]==[B[n][j] for j in range(n+1)],'Conditional-law coefficient differs from source')
        need(cuts[n][0]==0 and cuts[n][-1]==U and all(a<c for a,c in zip(cuts[n],cuts[n][1:])), 'Mean partition not complete')
        need(all(0<=v<=U for v in stocks[n]),'Policy may leave inventory interval')
    def action(n,y,m):
        if m==0:threshold=stocks[n][0]
        else:threshold=next(stocks[n][i] for i in range(n+1) if cuts[n][i]<m<=cuts[n][i+1])
        return max(y,threshold)
    def worst(n,x,m):
        if m==0:return ((Fraction(0),Fraction(1)),)
        if x==U:return tuple((d,p) for d,p in [(Fraction(0),1-m/U),(U,m/U)] if p)
        j=next(j for j in range(-1,n-1) if A[n][j]<m<=A[n][j+1])
        if x<B[n][j+1]:
            lo,hi=A[n][j],A[n][j+1];pairs=[(lo,(hi-m)/(hi-lo)),(hi,(m-lo)/(hi-lo))]
        else:
            k=next(k for k in range(j+1,n) if B[n][k]<=x<B[n][k+1]);high=A[n][k];pairs=[(Fraction(0),1-m/high),(high,m/high)]
        return tuple((d,p) for d,p in pairs if p)
    def source_g(n,x,m):
        if x==U:return n*(U-m)
        if m==0:return n*x
        j=next(j for j in range(-1,n-1) if A[n][j]<m<=A[n][j+1])
        if x<B[n][j+1]:return -b*x+(b+n)*B[n][j+1]+(n*b-(b+1)*(j+1))*m
        k=next(k for k in range(n) if B[n][k]<=x<B[n][k+1])
        return n*x-(b+n)*m*x/A[n][k]+(n-k)*b*m
    initial=action(T,x0,mu);need(rat(variables['initial_post_order'])==initial,'Initial action differs from declared full policy')
    states={(x0,mu):Fraction(1)};total=Fraction(0);visits=0;minimum_checks=0;periods=[]
    for elapsed in range(T):
        n=T-elapsed;next_states=defaultdict(Fraction);cost=Fraction(0);mean_total=Fraction(0);mass_total=Fraction(0)
        need(time.monotonic()<=deadline,'Verification time allowance exceeded')
        # On this optimal policy, the author q law has at most one positive
        # continuation branch; zero demand is absorbing. This is endogenous,
        # never a constraint added to MAR. At most elapsed+1 states result.
        need(len(states)<=elapsed+1,'Author-law state count invariant failed')
        for (y,m),mass in states.items():
            visits+=1;need(visits<=max_state_visits,'Verification state resource allowance exceeded');x=action(n,y,m)
            need(mass>0 and -U<=y<=U and 0<=m<=U and 0<=x<=U and x>=y,'Policy/stock/order feasibility violated')
            gx=source_g(n,x,m)
            # g is continuous piecewise affine with breakpoints B_j. Checking
            # every feasible endpoint proves the chosen constrained minimum.
            for endpoint in sorted({max(y,Fraction(0)),U,*[z for z in B[n].values() if max(y,0)<=z<=U]}):
                need(gx<=source_g(n,endpoint,m),'Action fails exact global piecewise-linear minimum certificate');minimum_checks+=1
            law=worst(n,x,m);need(sum(p for d,p in law)==1 and sum(d*p for d,p in law)==m,'Conditional normalization/martingale failure')
            need(all(0<=d<=U and p>0 for d,p in law),'Conditional support/probability invalid')
            need(sum(d>0 for d,p in law)<=1,'Optimal law has more than one nonzero continuation')
            for d,p in law:
                weight=mass*p;cost+=weight*(b*max(d-x,0)+max(x-d,0));mean_total+=weight*d;mass_total+=weight
                next_states[(x-d,d)]+=weight
        need(mass_total==1 and mean_total==mu,'Unconditional normalization/marginal mean failure')
        total+=cost;periods.append({'period':elapsed+1,'expected_original_cost':out(cost),'states':len(states)});states=dict(next_states)
    need(total==source_g(T,initial,mu),'Forward original-cost expectation differs from source g certificate')
    if 'objective_exact' in result:
        need(rat(result['objective_exact'])==total,'Reported exact objective differs from original costs')
    shown=result.get('objective_value')
    if shown is not None:need(type(shown) in (int,float) and math.isfinite(shown) and shown==float(total),'Numeric objective presentation differs')
    return {'passed':True,'objective_exact':out(total),'evidence':{'global_policy_tables_checked':T,'full_rational_domain_preserved':True,
        'all_periods_checked':T,'state_visits':visits,'piecewise_minimum_inequalities':minimum_checks,'periods':periods,
        'original_costs_forward_summed':True,'conditional_martingale_and_marginal_means_exact':True,
        'general_initial_inventory':True,'source_theorem7_global_worst_case_basis':True,
        'proof_family_limit':'Accepts the disclosed Theorem3 policy/law representation; not a verifier for arbitrary submitted policy programs.'},'optimizer_calls':0,'gurobi_calls':0}
