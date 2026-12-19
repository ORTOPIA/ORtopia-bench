"""P0487 registered large-instance feasibility checks."""

import numpy as np

def tree(d):
    T=d['horizon'];Y=d['inventory'];cap=d['price_upper'];debt=d['debt']
    # A purchase contributes a new independent revenue amount. A sequence
    # of rejections carries its previous revenue forward with no extra copy.
    sold=np.array([0],dtype='i4');last=np.array([-1],dtype='i4');first=0
    last_parts=[];sell_parts=[];keep_parts=[];sold_parts=[]
    for t in range(T):
        count=len(sold);ids=np.arange(first,first+count,dtype='i4')
        first_next=first+count
        next_sold=[];next_last=[]
        branches=[]
        remaining=T-t-1
        for purchase in (True,False):
            units=sold+int(purchase);ref=ids if purchase else last
            possible=(units+np.minimum(Y-units,remaining))*cap>debt
            live=possible & (units<Y) & (remaining>0)
            terminal=possible & ~live & (units*cap>debt)
            child=np.full(count,-1,dtype='i4')
            child[live]=np.arange(first_next,first_next+np.count_nonzero(live),dtype='i4')
            # Negative codes store terminal revenue ids, while -1 denotes zero.
            child[terminal]=-2-ref[terminal]
            first_next+=np.count_nonzero(live)
            next_sold.append(units[live]);next_last.append(ref[live]);branches.append(child)
        sold_parts.append(sold);last_parts.append(last);sell_parts.append(branches[0]);keep_parts.append(branches[1])
        first+=count;sold=np.concatenate(next_sold);last=np.concatenate(next_last)
    last=np.concatenate(last_parts);sell=np.concatenate(sell_parts);keep=np.concatenate(keep_parts);sold=np.concatenate(sold_parts)
    payoff=np.unique(np.r_[-2-sell[sell<-1],-2-keep[keep<-1]])
    return last,sell,keep,sold,payoff

def verify(d,a,s):
    prior,sell,keep,sold,term=tree(d)
    p=np.asarray(s['price']);cap=d['price_upper'];B=d['debt']
    if p.shape!=(len(prior),) or not np.all(np.isfinite(p)) or np.any(p< -2e-6) or np.any(p>cap+2e-6):
        return dict(passed=False,objective=0.)
    p=np.clip(p,0.,cap)
    rev=np.empty(len(p));weights=np.zeros(len(p));weights[0]=1.;profit=0.
    # Independent forward replay accumulates terminal cash flow under the
    # returned policy, rather than checking the same backward equations.
    for j in range(len(p)):
        rev[j]=p[j]+(rev[prior[j]] if prior[j]>=0 else 0.)
        no_sale=(p[j]/cap)**d.get('shape',1.)
        for child,prob in ((sell[j],1.-no_sale),(keep[j],no_sale)):
            mass=weights[j]*prob
            if child>=0:weights[child]+=mass
            elif child < -1:profit+=mass*max(0.,rev[-2-child]-B)
    return dict(passed=bool(abs(profit-s['root_value'][0])<=2e-5*max(1.,profit)),objective=float(profit))
