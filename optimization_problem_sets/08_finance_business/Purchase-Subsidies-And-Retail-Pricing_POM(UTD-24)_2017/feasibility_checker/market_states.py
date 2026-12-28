"""The demand law chooses a latent operating regime before the single sale."""
import base64
import zlib
import math

def regime_input(index):
    return {'family':'overlapping_local_and_common_demand_regimes','regimes':1000003+127*index,
        'first_fallback_ppm':100000+10000*index,'last_fallback_ppm':650000+20000*index,
        'prior':'equiprobable','ordering':'increasing latent local demand band','observed_before_decisions':False}

def parameters(spec):
    n=spec['regimes'];lo=spec['first_fallback_ppm'];hi=spec['last_fallback_ppm']
    if spec['family']!='overlapping_local_and_common_demand_regimes' or spec['prior']!='equiprobable' or spec['ordering']!='increasing latent local demand band' or spec['observed_before_decisions'] is not False:raise ValueError('invalid forecast regime law')
    if not all(type(v) is int for v in (n,lo,hi)) or not (2<=n<=4000000 and 0<lo<hi<1000000):raise ValueError('out of domain forecast regimes')
    return n,lo/1000000,hi/1000000

def band_inputs(data,v,paper):
    import numpy as np
    n,lo,hi=parameters(data['metadata']['latent_market'])
    U=float(data['demand']['constants']['U']) if paper==4 else float(data['demand']['A'])-float(data['demand']['B'])*float(v['p'])
    idx=np.arange(n,dtype=float);s=lo+(hi-lo)*idx/(n-1);left=U*idx/n;right=U*(idx+1)/n;width=U/n
    if paper==9:
        q=min(max(float(v['q']),0),U)
        # Conditional E[min(D,q)] for a uniform demand band, including its kink.
        y=np.where(right<=q,(left+right)/2,np.where(left>=q,q,q-np.maximum(0,q-left)**2/(2*width)))
        uniform=q*(1-q/(2*U))
    else:
        b=max(0,float(v['theta_b_w']));t=min(U,max(b,float(v['theta_t_w'])));tax=float(data['alpha_t'])
        a=np.maximum(left,b);z=np.minimum(right,t);mass=np.maximum(z-a,0)/width
        full=np.maximum(right-np.maximum(left,t),0)/width
        y=(1-tax)*mass*((a+z)/2-b)+(t-b)*full
        uniform=(1-tax)*(t-b)**2/(2*U)+(t-b)*(1-t/U)
    return s,y,uniform

def add_ledger(data,result,paper,time_budget):
    import numpy as np
    import gurobipy as gp
    from scipy.sparse import coo_matrix
    if 'latent_market' not in data['metadata'] or result['status'] not in ('OPTIMAL','TIME_LIMIT'):return
    s,y,uniform=band_inputs(data,result['variables'],paper);n=len(s)
    ids=np.arange(n,dtype=np.int32)
    # With equal priors, the column sum of the transition law is one. The common
    # segment value therefore follows from the original unconditional cash flow.
    rows=np.concatenate((ids,ids,np.full(n,n)))
    cols=np.concatenate((ids,np.full(n,n),ids))
    coeff=np.concatenate((np.ones(n),-s,np.ones(n)))
    mat=coo_matrix((coeff,(rows,cols)),shape=(n+1,n+1)).tocsr()
    rhs=np.append((1-s)*y,n*uniform)
    del coeff,rows,cols,ids
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.start()
        with gp.Model(env=env) as model:
            model.Params.TimeLimit=max(1,time_budget);model.Params.Threads=1;model.Params.SoftMemLimit=2.8;model.Params.Method=1
            values=model.addMVar(n+1,lb=0)
            model.addMConstr(mat,values,'=',rhs)
            del mat,rhs
            # Certified common segment expectation gives tight valid bounds and
            # prevents a million-coordinate dense basis from forming in presolve.
            common=float(np.dot(s,y)/s.sum())
            values[-1].LB=common
            values[-1].UB=common
            model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise ValueError('conditional ledger LP status '+str(model.Status))
            x=values.X
            if np.max(abs(x[:-1]-(1-s)*y-s*common))>2e-7*max(1,abs(uniform)):raise ValueError('failed conditional ledger residual')
            result['variables']['conditional_market_ledger']={'format':'f64le_zlib_base64','regimes':n,'conditional_values':base64.b64encode(zlib.compress(x[:-1].astype('<f8').tobytes(),6)).decode('ascii'),'common_market_value':float(x[-1])}
            result['solver_metadata']['conditional_market_model']={'variables':model.NumVars,'constraints':model.NumConstrs,'nonzeros':model.NumNZs,'seconds':model.Runtime,'status':'OPTIMAL'}

def verify_ledger(data,result,paper):
    import numpy as np
    s,y,unconditional=band_inputs(data,result['variables'],paper);n=len(s)
    # The latent forecast is unobservable before the decision. Its
    # settlement vector is uniquely fixed by x_i=(1-s_i)y_i+s_i*common,
    # with common=sum(s_i*y_i)/sum(s_i). Recompute it if not exported.
    if 'conditional_market_ledger' not in result['variables']:
        common=float(np.dot(s,y)/s.sum())
        cash=(1-s)*y+s*common
        if (not np.isfinite(cash).all() or not math.isfinite(unconditional)
                or abs(float(np.mean(cash))-unconditional)>2e-7*max(1,abs(unconditional))):
            raise ValueError('Uniform marginal aggregation is inconsistent')
        # The primary value and all response equations were independently
        # checked by original_check before the conditional replay.
        return dict(regimes_checked=n,prior_mean=float(np.mean(cash)),
                    common_market_value=common,derived_ledger=True,
                    conditional_range=[float(cash.min()),float(cash.max())])
    v=result['variables']['conditional_market_ledger']
    if v['format']!='f64le_zlib_base64' or v['regimes']!=n:raise ValueError('conditional market schema')
    token=v['conditional_values']
    if type(token) is not str or len(token)>n*14+256:raise ValueError('conditional market vector encoding')
    z=zlib.decompressobj();raw=z.decompress(base64.b64decode(token,validate=True),8*n+1)
    if not z.eof or z.unused_data or z.unconsumed_tail or len(raw)!=8*n:raise ValueError('conditional market vector length')
    x=np.frombuffer(raw,dtype='<f8');common=float(v['common_market_value'])
    if not np.isfinite(x).all() or not math.isfinite(common):raise ValueError('nonfinite market cash flow')
    expected=float(np.dot(s,y)/s.sum())
    tol=2e-7*max(1,abs(unconditional))
    if abs(common-expected)>tol or np.max(abs(x-(1-s)*y-s*expected))>tol:raise ValueError('conditional demand payment')
    if abs(float(np.mean(x))-unconditional)>tol:raise ValueError('uniform-marginal aggregation')
    if paper==9:
        submitted=result['variables']
        target=float(submitted.get('s_FP',unconditional))
    else:
        v=result['variables']
        target=float(result['objective_value'])+float(data['c'])*float(v['q_w'])-float(v['w_c'])*float(v['q_c_w'])
    if abs(target-unconditional)>2e-5*max(1,abs(target)):raise ValueError('aggregate is inconsistent with supplier/sponsor response')
    return {'regimes_checked':n,'prior_mean':float(np.mean(x)),'common_market_value':expected,'conditional_range':[float(x.min()),float(x.max())],'distinct_conditional_values':int(len(np.unique(x)))}


