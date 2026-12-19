import numpy as np

from numba import njit


@njit
def solution(price_problem,H,lo,hi,start,act,amount,prob,prices,h,b):
    offsets=np.zeros(H+1,np.int64)
    for t in range(H):
        offsets[t+1]=offsets[t]+hi[t]-lo[t]+1
    size=offsets[-1]
    val=np.empty(size); policy=np.empty(size,np.uint8)
    actions=0; violation=0.0
    for t in range(H-1,-1,-1):
        for stock in range(lo[t],hi[t]+1):
            pos=offsets[t]+stock-lo[t]
            best=-np.inf if price_problem else np.inf
            pick=0
            for a in range(len(act)):
                score=0.
                for k in range(len(prob)):
                    demand=amount[a,k]
                    end=max(0,stock-demand)
                    if price_problem:
                        nxt=end
                        now=prices[a]*min(stock,demand)
                    else:
                        nxt=end+act[a]
                        now=(h*end+b*max(0,demand-stock)) if t>0 else 0.
                    if t+1<H:
                        future=0. if price_problem and nxt==0 else val[offsets[t+1]+nxt-lo[t+1]]
                    elif price_problem:
                        future=0.
                    else:
                        future=0.
                        for z in range(len(prob)):
                            y=amount[0,z]
                            future+=prob[z]*(h*max(0,nxt-y)+b*max(0,y-nxt))
                    score+=prob[k]*(now+future)
                actions+=1
                if (price_problem and score>best) or (not price_problem and score<best):
                    best=score;pick=a
            val[pos]=best;policy[pos]=pick
    # Independent primal check of every Bellman row and policy equality, using a distinct dot-product sum.
    for t in range(H):
        for stock in range(lo[t],hi[t]+1):
            pos=offsets[t]+stock-lo[t]
            for a in range(len(act)):
                outcomes=np.zeros(len(prob))
                for k in range(len(prob)):
                    q=amount[a,k];served=min(stock,q); rem=stock-served
                    x=rem if price_problem else rem+act[a]
                    if price_problem:
                        outcomes[k]=prices[a]*served
                    elif t:
                        outcomes[k]=h*rem+b*(q-served)
                    if t+1<H and (not price_problem or x>0):
                        outcomes[k]+=val[offsets[t+1]+x-lo[t+1]]
                    elif t+1==H and not price_problem:
                        for z in range(len(prob)):
                            qq=amount[0,z];outcomes[k]+=prob[z]*(h*max(x-qq,0)+b*max(qq-x,0))
                gap=val[pos]-np.dot(prob,outcomes)
                violation=max(violation,abs(gap) if a==policy[pos] else (-gap if price_problem else gap))
    # Forward propagation under the saved policy from the unique initial inventory.
    m=max(hi[-1]+act.max()+2,start+2)
    mass=np.zeros(m);mass[start]=1.; performance=0.
    for t in range(H):
        dest=np.zeros(m)
        if price_problem:dest[0]=mass[0]
        for stock in range(lo[t],hi[t]+1):
            a=policy[offsets[t]+stock-lo[t]]
            for k in range(len(prob)):
                z=amount[a,k];p=mass[stock]*prob[k];rem=max(stock-z,0)
                if price_problem:
                    performance+=p*prices[a]*min(z,stock);dest[rem]+=p
                else:
                    if t:performance+=p*(h*rem+b*max(z-stock,0))
                    dest[rem+act[a]]+=p
        mass=dest
    if not price_problem:
        for x in range(len(mass)):
            for z in range(len(prob)):
                q=amount[0,z];performance+=mass[x]*prob[z]*(h*max(x-q,0)+b*max(q-x,0))
    return val[0],policy,offsets,actions,performance,mass.sum(),violation

def run_grid(spec):
    pricing="inventory" in spec
    H=spec["horizon"]
    times=np.arange(H,dtype=np.int64)
    if pricing:
        x0=spec["inventory"]; act=np.array(spec["demand_menu"]);a=spec["intercept"];slope=spec["slope"]
        price=(a-act)/slope
        tail=spec["shock_tail"];prob=np.array([tail,1.-2.*tail,tail])
        amounts=act[:,None]+np.array([-1,0,1])[None,:]
        lo=np.maximum(1,x0-5*times);hi=np.full(H,x0,dtype=np.int64)
        h=b=0.
    else:
        x0=0;act=np.arange(spec["order_cap"]+1);price=np.zeros(len(act))
        prob=np.array(spec["masses"]); vals=np.array(spec["demand"])
        amounts=np.tile(vals,(len(act),1))
        h=spec["holding"];b=spec["lost"];lo=0*times;hi=spec["order_cap"]*times
    require(abs(prob.sum()-1)<1e-14 and prob.min()>0, "demand probabilities")
    total,pol,off,rows,forward,mass,residual=solution(pricing,H,lo,hi,x0,act,amounts,prob,price,h,b)
    scale=max(1.,abs(total))
    require(len(pol)==int(sum(hi-lo+1)) and rows==len(pol)*len(act),"Bellman LP dimension")
    require(abs(mass-1)<1e-10 and abs(total-forward)<=1e-9*scale and residual<3e-7,"primal/forward check")
    if pricing:
        # Same additive centered law on all continuous prices. Full menus are admissible.
        require(np.allclose(spec["continuous_price_interval"],[min(price),max(price)]),"continuous price endpoints")
        upper=min(float(max(price)*x0),H*(a*a/(4*slope)))
        source={"claim":"admissible discrete-price feedback lower bound and physical upper bound",
                "lower":float(forward-1e-8*scale),"upper":upper+1e-8*scale,
                "upper_proof":"Total sales cannot exceed initial inventory. Expected period revenue is bounded by max_p p f(p), since demand is nonnegative."}
    else:
        # Exact one-period newsvendor lower and physical PIL comparison at a constructed target.
        mu=float(vals@prob)
        lower=min(sum(prob*(h*np.maximum(v-vals,0)+b*np.maximum(vals-v,0))) for v in vals)
        targets=[0.,.5,1.,1.5,2.,2.5,3.]
        def upper_cost(u):
            if u==0:return b*mu
            z=vals[:,None]+vals[None,:];stock=u+mu
            return float(prob@(h*np.maximum(stock-z,0)+b*np.maximum(z-stock,0))@prob)
        u=min(targets,key=upper_cost)
        source={"claim":"bounds for both original infinite-average optima, all policies and fixed-target PIL",
                "lower":float(lower)-1e-10,"upper":upper_cost(u)+1e-10,"witness_U":u,
                "proof":"Inventory at review precedes independent demand, giving the one-period newsvendor lower bound. Lemma 8 and (26) bound the admissible PIL target's expected cost; U=0 costs penalty times mean demand.",
                "PIL_original_control_count":1}
    v=float(total if pricing else total/H)
    return {"verified":True,"variables":len(pol),"constraints":int(rows),"objective":v,
            "objective_type":"maximum total expected revenue" if pricing else "minimum expected cost averaged over periods 1 through H",
            "finite_claim":"numerical Bellman optimum of the finite menu; residual and independent forward-policy check",
            "bellman_row_violation":float(residual),"forward_policy_objective":float(forward if pricing else forward/H),
            "probability_mass":float(mass),"original":source,
            "scale_count":"one value variable per reachable decision state, one Bellman inequality per action; boundary constants excluded"},{
                "actions":pol,"offsets":off,"inventory_first":lo}

def require(test, message):
    if not test:
        raise ValueError(message)
