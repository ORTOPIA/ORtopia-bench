"""All rows of the selected exact uniform-demand contract formulation (7)."""
from group_04_21_common import Rows, decisions, failure, number, require, solver
SOURCE_PATH = None


from market_states import verify_ledger

def original_check(data, result, source_path=None):
    try:
        v = solver(__file__, source_path or SOURCE_PATH).validate(data)
        x = decisions(result)
        names = {'w_c','w_t','q_w','q_c_w','q_t_w','theta_b_w','theta_t_w','z_0','z_b','z_t'} | {'r_'+str(j) for j in range(1,14)}
        require(set(x) == names, 'Exactly all 23 decision coordinates are required')
        x = {k:number(x[k]) for k in names}
        rows = Rows()
        U,c,K,a,at = (v[k] for k in ('U','c','K','alpha_b','alpha_t'))
        w,t,q,qc,qt,b,bt = (x[k] for k in ('w_c','w_t','q_w','q_c_w','q_t_w','theta_b_w','theta_t_w'))
        for k in ('w_c','w_t'): rows.domain(k,x[k],c,1)
        for k in ('q_w','q_c_w','q_t_w','theta_b_w','theta_t_w'): rows.domain(k,x[k],0)
        for k in ('z_0','z_b','z_t'): rows.domain(k,x[k],0,1,integer=True)
        rows.le('ordered_contract_prices', w,t)
        rows.le('cash_quantity', qc,q)
        rows.eq('quantity_split',qt,q-qc)
        rows.le('threshold_order',b,bt)
        rows.eq('repayment_identity',bt,b+t*qt)
        rows.le('order_envelope',q,U)
        rows.le('threshold_envelope',bt,q)
        rows.le('efficient_bank_root',(1+a)*b,U)
        rows.eq('one_response_regime',x['z_0']+x['z_b']+x['z_t'],1)
        recovery=b-(1+a)*b*b/(2*U)
        marginal=1-(1+a)*b/U
        residuals={1:q-U*(1-w),2:qc-q,3:b,4:bt,5:K-w*q,6:qc-q,7:bt-b,
            8:w*q-K-recovery,9:(1-q/U)*marginal-w*(1-b/U),10:t*marginal-w,
            11:t*marginal-w,12:w*qc-K-recovery,13:t*(1-bt/U)-(1-q/U)}
        for j,r in residuals.items():
            rows.eq('residual_definition_'+str(j),x['r_'+str(j)],r)
            branch = 'z_0' if j<=5 else 'z_b' if j<=10 else 'z_t'
            if round(x[branch]) == 1:
                if j in (5,10): rows.le('active_branch_'+str(j),0,r)
                else: rows.eq('active_branch_'+str(j),r,0)
        objective=-c*q+w*qc+(1-at)*(bt-b)**2/(2*U)+(bt-b)*(1-bt/U)
        return rows.finish(objective,result,formulation='full contract (7), exact registered Uniform[0,U] response graph', generation_witness_conditions_imposed=False)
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
        report['conditional_market']=verify_ledger(data,result,4)
        return report
    except Exception as error:
        return failure(error)
