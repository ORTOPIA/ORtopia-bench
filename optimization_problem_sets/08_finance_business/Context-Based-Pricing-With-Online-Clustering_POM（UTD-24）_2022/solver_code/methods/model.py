import numpy as np

from scipy.special import expit


def solve(p):
    n=p["products"];prices=np.asarray(p["prices"]);k=len(prices); prior=np.asarray(p["latent_prior"])
    rng=np.random.default_rng(p["seed"]); theta=np.asarray(p["cluster_parameters"])
    # Product-to-cluster membership is unknown; each candidate catalog has all three distinct types.
    while True:
        first_catalog=rng.permutation(n)%3
        sign=rng.choice([-1,1],size=n)
        cluster=np.stack([first_catalog,(first_catalog+sign)%3,(first_catalog-sign)%3])
        # Canonical partitions, independent of the names assigned to cluster labels.
        partitions=[tuple(tuple(np.flatnonzero(row==v)) for v in sorted(set(row),key=lambda v:np.flatnonzero(row==v)[0])) for row in cluster]
        if all(len(set(row))==3 for row in cluster) and len(set(partitions))==3:
            break
    contexts=rng.uniform(-1,1,size=(2,n))
    q=rng.uniform(.75,1.25,n);q/=q.sum()
    coef=theta[cluster]
    probs=np.stack([expit(coef[:,:,0,None]+coef[:,:,1,None]*z[None,:,None]+coef[:,:,2,None]*prices) for z in contexts])
    require(len(set(tuple(v) for v in cluster))==len(prior) and (probs>0).all() and (probs<1).all(),"catalog or likelihood")
    # v(i,a,out,j): terminal best expected revenue for product j under the public posterior.
    # u(i): first decision for product i. View probability does not depend on its price.
    terminal_policy=np.empty((n,k,2,n),np.uint8)
    first_scores=np.zeros((n,k))
    residual=0.; product_states=0; rows=0; beliefs=[]
    for i in range(n):
        for a,price in enumerate(prices):
            success=probs[0,:,i,a]; pp=prior@success
            reward=price*pp
            for y,likelihood in enumerate((1-success,success)):
                py=prior@likelihood
                post=(prior*likelihood)/py
                beliefs.append(post)
                expected=np.einsum("r,rjk->jk",post,probs[1])*prices
                choices=expected.argmax(axis=1); terminal_policy[i,a,y]=choices
                maxima=expected[np.arange(n),choices]
                residual=max(residual, float(np.max(expected-maxima[:,None])))
                reward+=py*(q@maxima)
                product_states+=n;rows+=n*k
            first_scores[i,a]=reward
    unique=np.unique(np.round(beliefs,12),axis=0)
    require(len(unique)==n*k*2 and np.min(np.max(abs(unique-prior),axis=1))>1e-12,
            "duplicate or uninformative first-period feedback")
    first=first_scores.argmax(axis=1)
    root=float(q@first_scores[np.arange(n),first]);rows+=n*k
    by_world=[]
    # Evaluate the public policy from the true law directly, without using its Bayesian value arrays.
    for world in range(len(prior)):
        env=0.
        for i,a in enumerate(first):
            pr=probs[0,world,i,a];cash=prices[a]*pr
            for y,py in enumerate((1-pr,pr)):
                choice=terminal_policy[i,a,y]
                cash+=py*np.sum(q*prices[choice]*probs[1,world,np.arange(n),choice])
            env+=q[i]*cash
        # On [lo,hi], for a decreasing logistic, p*mu(p)<=hi*mu(lo).
        lo,hi=p["price_interval"]
        upper=0.
        for z in contexts:
            upper+=q@(hi*expit(coef[world,:,0]+coef[world,:,1]*z+coef[world,:,2]*lo))
        by_world.append({"fixed_environment":world,"lifted_policy_revenue":float(env),
                         "full_information_continuous_upper":float(upper+1e-10)})
        require(env<=upper+1e-10,"oracle bound")
    check=float(prior@[v["lifted_policy_revenue"] for v in by_world])
    require(abs(check-root)<1e-9 and rows==k*(n+product_states) and residual<1e-12,"conditional optimization")
    return {"verified":True,"variables":n+product_states,"constraints":rows,
            "objective":root,"finite_claim":"Optimal Bayesian expected income for the two periods and the three price actions, within numerical tolerance.",
            "forward_expected_revenue":check,"maximum_row_violation":residual,
            "scale_count":"Reachable individual terminal product values for each first view, first price, and purchase result, plus first product values. Each value has three price inequalities.",
            "source_evidence":"Implementable public policy, with a separate continuous-price upper bound for each fixed environment. The Bayesian optimum does not prove a frequentist learning theorem or identify the globally optimal original policy.",
            "fixed_laws":by_world}, {"first_price_index":first.astype(np.uint8),"next_price_index":terminal_policy}

def require(test, message):
    if not test:
        raise ValueError(message)
