"""Full ER2/ER3 uniform-family response graph and sponsor budget, no solving."""
from decimal import Decimal
from group_04_21_common import Rows, decisions, failure, number, require, solver
SOURCE_PATH = None


from market_states import verify_ledger

def original_check(data,result,source_path=None):
    try:
        # The original reader uses Decimal tokens. Restore that input convention
        # for callers using the standard JSON decoder, without changing strings,
        # booleans, integer tokens, or any supplied Decimal values.
        def exact_input(value):
            if type(value) is float: return Decimal(str(value))
            if isinstance(value,dict): return {k:exact_input(v) for k,v in value.items()}
            if isinstance(value,list): return [exact_input(v) for v in value]
            return value
        P=solver(__file__,source_path or SOURCE_PATH).validate_instance(exact_input(data))
        L,H,c,b,A,B=(float(P[k]) for k in ('L','H','c','b','A','B'))
        x=decisions(result)
        names=('r_P','p','q','h','z','k','U','theta','m','s_FP','b_FP','phi')
        if set(x)=={'r_P','p','q'}:
            # The original controls determine the entire response graph.
            # Never replace p or q by the predicted response: the rows below
            # check their submitted values against that response.
            from math import sqrt
            r,p,q=(number(x[t]) for t in ('r_P','p','q'))
            h=c-r
            U=A-B*p
            require(p>0 and U>0 and h>=0,'Outside the finite price response domain')
            z=(A+sqrt(A*A+8*B*A*h))/(4*B)
            m=min(q,U)
            sales=m-m*m/(2*U)
            x=dict(x,h=h,z=z,k=max(z,L),U=U,theta=h/p,m=m,
                   s_FP=sales,b_FP=r*q,phi=p*sales-h*q)
        require(set(x)==set(names),'Expected r_P, p and q alone or the full 12-coordinate graph')
        x={k:number(x[k]) for k in names}
        r,p,q,h,z,k,U,theta,m,S,E,Phi=(x[k] for k in names)
        rows=Rows()
        for key in ('r_P','q','h','z','k','m','s_FP','b_FP'):rows.domain(key,x[key],0)
        rows.domain('p',p,L,H);rows.domain('U',U,A-B*H,A-B*L);rows.domain('theta',theta,0,1)
        rows.eq('finite_response_net_cost',h,c-r)
        rows.le('positive_price_root_branch',A,2*B*z)
        rows.eq('global_price_response_root',2*B*z*z,A*z+A*h)
        rows.eq('lower_price_endpoint',k,max(z,L));rows.eq('upper_price_endpoint',p,min(k,H))
        rows.eq('uniform_support',U,A-B*p)
        rows.eq('inverse_survival_argument',p*theta,h)
        rows.eq('selected_quantity_response',q,U*(1-theta))
        rows.eq('sales_minimum',m,min(q,U))
        rows.eq('expected_sales',2*U*S,2*U*m-m*m)
        rows.eq('original_profit',Phi,p*S-h*q)
        rows.eq('subsidy_expenditure',E,r*q)
        rows.le('sponsor_budget',E,b)
        return rows.finish(S,result,formulation='ER2/ER3 exact finite selected follower response; smallest full-cost quantity')
    except Exception as exc:
        return failure(exc)


def check(data,result,source_path=None):
    if 'latent_market' not in data.get('metadata',{}):
        return original_check(data,result,source_path)
    try:
        if not isinstance(result.get('variables'),dict):raise ValueError('Missing financial variables')
        original=dict(result,variables={k:v for k,v in result['variables'].items() if k!='conditional_market_ledger'})
        report=original_check(data,original,source_path)
        if not report['passed']:return report
        report['conditional_market']=verify_ledger(data,result,9)
        return report
    except Exception as error:
        return failure(error)
