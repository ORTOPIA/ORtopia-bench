"""PrivateCov, determinant-triggered PrivateMLE and the original private pricing rule.

On the connected ring the feature matrix is 0.8 I + 0.6 P. Its least singular
value is at least 0.2. Thus changing any selection of observed class purchase
totals changes the likelihood score in a distinct direction. At an interior
fit strong convexity makes the corresponding estimators distinct.

An iid Gaussian triangle has an independent chi-square squared radius and
uniform direction. Subtree squared masses conditionally split by their beta
dimension ratios. Independent signs complete the original joint law. This
permits random access to each symmetric entry and the exact Frobenius norm
of the same draw with bounded memory. Releases retain the original dyadic
tree. For every eigenvalue x of E/rho with |x| <= r < 1, Taylor's theorem
bounds log(1+x) between x-x*x/(2*(1-r)**2) and x. Summation yields the
certified comparisons in determinant_interval.
"""
import base64
import math
import time
import zlib
import numpy as np
from scipy.special import expit


def noise_parameters(c):
    d1=c['delta1']/(2*(c['T']-1).bit_length());e1=c['eps1']/(2*(c['T']-1).bit_length()*math.log(1/d1))
    d2=c['delta2']/(2*c['D_infinity']);e2=c['eps2']/(2*math.sqrt(2*c['D_infinity']*math.log(1/d2)))
    return math.sqrt(2*math.log(1.25/d1))/e1,2*math.sqrt(8*math.log(2/d2)+4*e2)/e2,max(c['rho'],2*c['K']/e2)


def make(d,seed,case):
    c=dict(schema='full_rank_private_logistic_trajectory_v1',instance_id=case,d=d,T0=2**14,T=2**14+7,eps1=1.,delta1=.025,eps2=1.,delta2=.025,D_infinity=20,rho=2**14,gamma=.25,K=10.,random_seed=seed,
        customer_features='two adjacent preference attributes with loadings 4/5 and 3/5, rotating over one connected catalogue',model_family='bernoulli_logistic_single_product',replications=1)
    while c['T0']<3.82*noise_parameters(c)[0]*d:
        c['T0']*=2;c.update(T=c['T0']+7,rho=c['T0'])
    return c


def rng(c,stream,node=0,label=0):
    def split(x):return [int(x)&0xffffffff,int(x)>>32]
    return np.random.Generator(np.random.PCG64DXSM(np.random.SeedSequence([*split(c['random_seed']),stream,*split(node),*split(label)])))


def packed(x):
    x=np.ascontiguousarray(x,dtype='<f8');return {'encoding':'f64le_zlib_base64','length':x.size,'data':base64.b64encode(zlib.compress(x.tobytes(),3)).decode('ascii')}


def unpacked(x,d):
    if isinstance(x,list):a=np.asarray(x,dtype=float)
    else:
        if x['encoding']!='f64le_zlib_base64' or x['length']!=d:raise ValueError('Incorrect estimator encoding')
        dec=zlib.decompressobj();raw=dec.decompress(base64.b64decode(x['data'],validate=True),8*d+1)
        if len(raw)!=8*d or not dec.eof or dec.unused_data:raise ValueError('Invalid estimator byte count')
        a=np.frombuffer(raw,dtype='<f8')
    if a.shape!=(d,) or not np.isfinite(a).all():raise ValueError('Invalid dense coefficient vector')
    return a


def active_nodes(n):
    while n:
        yield n;n-=n&-n


def gaussian_summary(c,node):
    d=c['d'];count=d*(d-1)//2;diag=rng(c,7,node).standard_normal(d);radius2=float(rng(c,8,node).chisquare(count))
    return float(diag.sum()),float(np.dot(diag,diag)+2*radius2),radius2


def gaussian_entry(c,node,i,j):
    """One iid symmetric Gaussian innovation, with consistent random access to any entry."""
    if i==j:return float(rng(c,7,node).standard_normal(c['d'])[i])
    if i<j:i,j=j,i
    count=c['d']*(c['d']-1)//2;idx=i*(i-1)//2+j;tree=1;sq=float(rng(c,8,node).chisquare(count))
    while count>1:
        k=count//2;frac=rng(c,9,node,tree).beta(k/2,(count-k)/2)
        if idx<k:sq*=frac;tree*=2;count=k
        else:sq*=1-frac;tree=2*tree+1;idx-=k;count-=k
    return math.sqrt(sq)*(1 if rng(c,10,node,tree).integers(2) else -1)


def forward(x):return .8*x+.6*np.roll(x,-1)
def adjoint(x):return .8*x+.6*np.roll(x,1)


def true_demand(c):
    theta=rng(c,4).standard_normal(c['d']);theta/=np.linalg.norm(theta);return expit(forward(theta))


def observation_at(c,t):
    """Replay the zero-based customer on the supplied single product."""
    if not 0<=t<c['T']:raise IndexError('Customer outside the trajectory')
    price,sale=rng(c,1),rng(c,2);price.bit_generator.advance(t);sale.bit_generator.advance(t)
    return (float(price.random()) if t<c['T0'] else 1.),int(sale.random()<true_demand(c)[t%c['d']])


def covariance_entry(c,n,i,j):
    """Noisy empirical covariance before addition of the original ridge."""
    d=c['d']
    if not(0<n<c['T'] and 0<=i<d and 0<=j<d):raise IndexError('Tree entry outside the trajectory')
    def visits(q):return n//d+int(q<n%d)
    empirical=(.64*visits(i)+.36*visits((i-1)%d)) if i==j else .48*(visits(i)*int((i+1)%d==j)+visits(j)*int((j+1)%d==i))
    sd=noise_parameters(c)[0]
    return empirical+sd*math.fsum(gaussian_entry(c,node,i,j) for node in active_nodes(n))


def observed(c,verify=False,deadline=math.inf):
    d=c['d'];n=c['T0'];truth=true_demand(c);prices=rng(c,1);purchases=rng(c,2)
    cnt=np.zeros(d,dtype=np.int64);money=[];width=min(d,2**20);px=np.empty(width);u=np.empty(width);sales=np.empty(width,dtype=bool)
    # Replaying different chunk sizes keeps the random paths identical. All
    # offers are generated from the independent price stream before their sale.
    if verify:width=max(1,width//2+11)
    t=0
    while t<n:
        if time.monotonic()>=deadline:raise TimeoutError('The original pricing trajectory exceeded its per-instance budget')
        i=t%d;k=min(n-t,width,d-i);prices.random(out=px[:k]);purchases.random(out=u[:k]);np.less(u[:k],truth[i:i+k],out=sales[:k]);cnt[i:i+k]+=sales[:k]
        money.append(float(np.sum(px[:k],where=sales[:k])));t+=k
    visits=np.full(d,n//d,dtype=np.int64);visits[:n%d]+=1
    return truth,cnt,visits,math.fsum(money),purchases


def determinant_interval(c,n,cache):
    # log det(rho I + E) - d log(rho). The matrix is never replaced by
    # its expectation. The interval applies to all entries of this draw.
    d=c['d'];sd,_,_=noise_parameters(c);members=list(active_nodes(n))
    for node in members:
        if node not in cache:cache[node]=gaussian_summary(c,node)
    trace=(n+sd*math.fsum(cache[x][0] for x in members))/c['rho']
    # A = X' diag(visits) X, X=.8 I+.6 shift, operator norm <=1.4.
    emp_norm=1.96*math.ceil(n/d)
    emp_frob=math.sqrt(d*(1+2*.48**2))*math.ceil(n/d) if d>2 else math.sqrt(d)*emp_norm
    error=sd*math.fsum(math.sqrt(cache[x][1]) for x in members)
    spectral=(emp_norm+error)/c['rho'];frob=(emp_frob+error)/c['rho']
    if spectral>=1:raise ValueError('Cannot certify positive definiteness for this release')
    rem=frob*frob/(2*(1-spectral)**2);pad=1.e-9*(1+abs(trace)+rem)
    return trace-rem-pad,trace+pad,c['rho']*(1-spectral),members


def objective_fit(c,obs,visits,which):
    _,sigma,ridge=noise_parameters(c);w=sigma*rng(c,3,which).standard_normal(c['d'])
    def at_penalty(lam):
        penalty=ridge+lam;z=adjoint(obs-.5*visits)-w
        if visits.max()*1.96/(4*penalty)<.25:
            for _ in range(24):
                update=adjoint(obs-visits*expit(forward(z/penalty)))-w
                if np.max(abs(z-update))<1e-10:z=update;break
                z=update
            return z/penalty
        from scipy.optimize import minimize
        def fg(x):
            u=forward(x);return (np.sum(visits*np.logaddexp(0,u)-obs*u)+.5*penalty*(x@x)+w@x,adjoint(visits*expit(u)-obs)+penalty*x+w)
        def hp(x,s):
            mu=expit(forward(x));return adjoint(visits*mu*(1-mu)*forward(s))+penalty*s
        r=minimize(fg,np.zeros(c['d']),jac=True,hessp=hp,method='trust-ncg',options={'gtol':1e-10,'maxiter':400});return r.x
    theta=at_penalty(0.)
    if np.linalg.norm(theta)>2:
        from scipy.optimize import brentq
        hi=max(ridge,np.linalg.norm(w)+2*visits.max()*math.sqrt(c['d']))
        while np.linalg.norm(at_penalty(hi))>2:hi*=2
        lam=brentq(lambda a:np.linalg.norm(at_penalty(a))-2,0.,hi,xtol=1e-11,rtol=1e-13);theta=at_penalty(lam)
    return theta


def simulate(c,digest,submission=None,time_limit=3600):
    start=time.monotonic();d=c['d'];T0=c['T0'];assert 2<=d<=2_000_000 and T0>1 and T0&(T0-1)==0 and c['T']==T0+7 and c['replications']==1
    if not (c['rho']>=1 and c['gamma']>0 and 0<c['eps1'] and 0<c['eps2'] and 0<c['delta1']<1 and 0<c['delta2']<1 and c['K']>=10 and c['D_infinity']>0):raise ValueError('Invalid privacy or demand primitives')
    verify=submission is not None
    if verify and (submission.get('status')!='policy_evaluated' or submission.get('input_sha256')!=digest or submission.get('exploratory_offers')!={'stream':'independent_uniform_01','length':T0,'seed':c['random_seed']}):raise ValueError('Input or exploratory offering stream mismatch')
    actions=dict(adaptive_price=1.,adaptive_customers=c['T']-T0,maximizing_interval=[1.,1.])
    if verify and (submission.get('actions')!=actions or submission.get('adaptive_offers')!=[1.]*(c['T']-T0)):raise ValueError('Incorrect largest price maximizer')
    if not 0<time_limit<=3600:raise ValueError('Use a shared budget in (0,3600]')
    truth,obs,count,base_revenue,purchases=observed(c,verify,start+time_limit);history_sales=int(obs.sum());E0=float(np.dot(truth,count));revenue=base_revenue;adaptive_expected=[]
    cache={};accepted=(0.,0.);certs=[];calls=[];minimum_visits=None;draws=[];rad_floor=0.;last_theta=np.zeros(d);checked=[]
    for n in range(T0,c['T']):
        if time.monotonic()>=start+time_limit:raise TimeoutError('The original pricing trajectory exceeded its per-instance budget')
        lo,hi,eig,ns=determinant_interval(c,n,cache);gate=False
        if len(calls)<c['D_infinity']:
            if lo>accepted[1]+math.log(2):gate=True
            elif hi>=accepted[0]+math.log(2):raise ValueError('Strict doubling comparison not numerically certified')
        if gate:
            call=len(calls)+1;accepted=(lo,hi);rad_floor=eig
            if verify:
                submitted=submission['mle_calls'][call-1]
                if submitted['period']!=n+1:raise ValueError('MLE call at the wrong gate')
                theta=unpacked(submitted['theta'],d)
            else:theta=objective_fit(c,obs,count,call)
            _,sd,ridge=noise_parameters(c);w=sd*rng(c,3,call).standard_normal(d)
            # When verifying, form the score in terms of observed failures and
            # successes rather than accepting the optimizer's fixed-point step.
            mu=expit(forward(theta));score=(count-obs)*mu-obs*(1-mu);grad=adjoint(score)+ridge*theta+w;norm=float(np.linalg.norm(theta))
            lam=max(0.,-float(theta@grad)/max(norm**2,1.e-100)) if norm>=2-1e-9 else 0.;residual=float(np.max(np.abs(grad+lam*theta)))
            if residual>1e-7 or norm>2+1e-9 or abs(lam*(norm-2))>1e-6:raise ValueError('Perturbed likelihood KKT or sphere violation')
            minimum_visits=int(np.min(count));changes=int(np.min(np.minimum(obs,count-obs)));assert minimum_visits>0 and changes>0
            evidence=dict(period=n+1,minimum_observed_customers=minimum_visits,minimum_successes_and_failures=changes,kkt_infinity_residual=residual,norm=norm,sphere_multiplier=lam)
            if verify:
                for k,v in evidence.items():
                    if k not in submitted or not math.isclose(submitted[k],v,rel_tol=1e-8,abs_tol=1e-10):raise ValueError('Incorrect fit diagnostic '+k)
            else:evidence['theta']=packed(theta)
            calls.append(evidence);last_theta=theta
        if rad_floor<=0 or expit(2)+c['gamma']/math.sqrt(rad_floor)>=1:raise ValueError('The exact price maximum must use the uncapped positive-slope branch')
        j=n%d;y=int(purchases.random()<truth[j]);obs[j]+=y;count[j]+=1;revenue+=y;adaptive_expected.append(float(truth[j]));draws.append(y)
        indices=[(0,1),(d//2,(d//2+1)%d),(d-1,0)]
        entries=[[i,j,covariance_entry(c,n,i,j)] for i,j in indices]
        certs.append(dict(observations=n,active_tree_nodes=ns,relative_logdet_lower=lo,relative_logdet_upper=hi,candidate_minimum_eigenvalue=eig,accepted=gate,sampled_covariance_entries=entries))
    if not calls:raise ValueError('The trajectory did not request an identifiable private fit')
    oracle=E0+math.fsum(adaptive_expected);expected=E0/2+math.fsum(adaptive_expected)
    if verify:
        if len(submission['mle_calls'])!=len(calls) or submission.get('adaptive_offers')!=[1.]*(c['T']-T0) or submission.get('adaptive_sales')!=draws:raise ValueError('Incorrect calls, adaptive offers, or sales')
        for key,value in [('realized_revenue',revenue),('expected_online_revenue',expected),('known_parameter_optimum',oracle),('expected_regret',oracle-expected)]:
            if not math.isfinite(submission[key]) or abs(submission[key]-value)>max(2e-8,4*math.ulp(value)):raise ValueError('Incorrect '+key)
        if submission.get('historical_purchases')!=history_sales or submission.get('covariance_tape')!={'encoding':'symmetric_gaussian_chi_beta_tree_v1','seed':c['random_seed'],'dimension':d,'releases':c['T']-1}:raise ValueError('Incorrect observation or covariance history')
        if submission.get('gate_certificates')!=certs:raise ValueError('Incorrect determinant certificate')
        return dict(passed=True,method='full chronological Bernoulli and uniform stream replay, certified Gaussian covariance determinants and full logistic KKT',actual_observations=T0,positive_and_negative_per_feature=calls[0]['minimum_successes_and_failures'],direct_mle_coordinates=d*len(calls),call_residuals=[r['kkt_infinity_residual'] for r in calls],replay_seconds=time.monotonic()-start)
    return dict(status='policy_evaluated',input_sha256=digest,actions=actions,exploratory_offers=dict(stream='independent_uniform_01',length=T0,seed=c['random_seed']),adaptive_offers=[1.]*(c['T']-T0),adaptive_sales=draws,historical_purchases=history_sales,
            covariance_tape=dict(encoding='symmetric_gaussian_chi_beta_tree_v1',seed=c['random_seed'],dimension=d,releases=c['T']-1),gate_certificates=certs,mle_calls=calls,realized_revenue=revenue,expected_online_revenue=expected,known_parameter_optimum=oracle,expected_regret=oracle-expected)
