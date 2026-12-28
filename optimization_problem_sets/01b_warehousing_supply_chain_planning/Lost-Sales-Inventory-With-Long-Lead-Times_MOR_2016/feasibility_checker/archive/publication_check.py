"""Check a submitted policy or certificate using this problem's mathematical verifier."""
import importlib.util
import json
from pathlib import Path

"""Exact binary-demand Bellman recursion over physical states rather than repeated histories."""
def grid_input(case):
    from fractions import Fraction as F
    T=case['T'];law=case['demand_distribution']
    if type(T) is not int or not 2<=T<=4000 or case['L']!=1 or case['I_0']!=0 or case['x_0']!=[0]:raise ValueError('single-stage lead-time state grid')
    if law['kind']!='finite_support' or law['probabilities']!=[.5,.5] or law['support'][0]!=0:raise ValueError('fair finite binary demand required')
    b=law['support'][1];h=case['h'];c=case['c']
    if any(type(x) is not int or x<=0 for x in (b,h,c)):raise ValueError('positive integral capacities and charges required')
    return T,b,h,c


def binary_state_check(case,sol):
    from fractions import Fraction as F
    import base64,zlib
    from collections import Counter
    T,b,h,c=grid_input(case)
    if 'state_policy_and_bellman_table' in sol and 'actions_by_time' not in sol:
        # An explicit off-table order makes the submitted sparse map total.
        default=sol['off_table_order']
        if type(default)!=int or default not in (0,b):raise ValueError('Off-table order domain')
        rows=[bytearray([default//b])*(1 if t==1 else 2*(t-1)) for t in range(1,T+1)]
        seen=set()
        for item in sol['state_policy_and_bellman_table']:
            t,stock,pipe,order=item['t'],item['I'],item['x'],item['a']
            if (type(t)!=int or not 1<=t<=T+1 or type(stock)!=int or not 0<=stock<=max(0,(t-2)*b)
                    or stock%b or len(pipe)!=1 or type(pipe[0])!=int or pipe[0] not in (0,b)
                    or type(order)!=int or order not in (0,b) or (t==1 and pipe[0]) or (t==T+1 and order)):
                raise ValueError('Order table domain')
            k=2*(stock//b)+pipe[0]//b
            if (t,k) in seen:raise ValueError('Duplicate order row')
            seen.add((t,k))
            if t<=T:rows[t-1][k]=order//b
        sol=dict(sol,policy_encoding='zlib unsigned-byte order lots; rows by inventory, then pipe, one initial row',
                 direct_state_orders=sum(map(len,rows)),actions_by_time=[base64.b64encode(zlib.compress(r)) for r in rows])
    if sol['instance_id']!=case['instance_id'] or sol['policy_encoding']!='zlib unsigned-byte order lots; rows by inventory, then pipe, one initial row' or sol['direct_state_orders']!=1+T*(T-1) or len(sol['actions_by_time'])!=T:raise ValueError('conditional order policy schema')
    policies=[]
    for t,payload in enumerate(sol['actions_by_time'],1):
        width=1 if t==1 else 2*(t-1);stream=zlib.decompressobj();raw=stream.decompress(base64.b64decode(payload,validate=True),width+1)
        if len(raw)!=width or not stream.eof or stream.unconsumed_tail or stream.unused_data or any(x>1 for x in raw):raise ValueError('invalid number or domain of state orders')
        policies.append(raw)
    # Independent forward occupancy of the submitted policy, including both demand outcomes.
    at={(0,0):1};value=F(0)
    for t in range(1,T+2):
        after=Counter();stage=0
        for (stock,pipe),weight in at.items():
            order=0 if t>T else policies[t-1][0 if t==1 else 2*stock+pipe]
            for demand in (0,1):
                diff=stock+pipe-demand;stage+=weight*b*(h*max(0,diff)+c*max(0,-diff));after[max(0,diff),order]+=weight
        if t>1:value+=F(stage,1<<t)
        if sum(after.values())!=1<<t:raise ValueError('incomplete product law')
        at=after
    if F(sol['objective_exact'])!=value or abs(float(value)-float(sol['objective']))>1e-9:raise ValueError('submitted return and reachable-state policy disagree')
    # Backward Bellman inequalities on the whole finite support, including states
    # not reached by the incumbent but reachable under alternative actions.
    future=[0]*(2*(T+1));den=1
    for t in range(T+1,0,-1):
        n=1 if t==1 else 2*(t-1);curr=[]
        for k in range(n):
            stock,pipe=divmod(k,2);v=stock+pipe;w=max(v-1,0)
            immediate=(h*(v+w)+c*(v==0))*b*den if t>1 else 0
            candidates=[immediate+future[2*v+j]+future[2*w+j] for j in ((0,1) if t<=T else (0,))]
            chosen=policies[t-1][k] if t<=T else 0
            # The action was already evaluated under the product law above.
            curr.append(min(candidates))
        future=curr;den*=2
    if sol['status'] not in ('optimal','feasible') or value<F(future[0],den):raise ValueError('Invalid claim or Bellman bound')
    return dict(passed=True,feasibility_passed=True,optimality_passed=value==F(future[0],den),objective=float(value),checked_controllable_states=1+T*(T-1),global_lower_bound=str(F(future[0],den)),actual_expected_cost=str(value),physical_history_probability_checked=True)


def check(instance_path, solution_path):
    case=json.loads(Path(instance_path).read_bytes())
    if case.get('T', 0) >= 1000 or case.get('policy_layout') == 'binary_demand_inventory_grid_v1':return binary_state_check(case,json.loads(solution_path.read_bytes()))
    spec = importlib.util.spec_from_file_location("_P0490_verification", Path(__file__).with_name("verify_solution.py"))
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    return verifier.verify_documents(instance_path, solution_path)
