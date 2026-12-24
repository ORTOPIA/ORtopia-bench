"""Single-battery robust V2G bids with overlapping finite regulation windows, eqs. 27--35."""
import numpy as np
from scipy import sparse
from core import csc_model




def structure(d,a):
    n=len(a['draw']);w=d['state_window'];g=d['state_budget_steps']
    # A unit reserve profile can activate one full interval at the beginning
    # of each of these disjoint windows. Depositing all uncertainty in one
    # period cannot certify this feasible activation pattern.
    pattern=np.zeros(n);pattern[::w]=1
    checks=dict(multiple_disjoint_activations=bool(pattern.sum()>g and np.convolve(pattern,np.ones(w),'full').max()<=g),
                overlapping_state_and_terminal_windows=bool(1<g<w<n and 1<d['terminal_budget_steps']<d['terminal_window']<n),
                nonproportional_bid_prices=bool(np.ptp(a['buy']/a['premium'])>.02),
                feasible_baseline=bool(np.all(a['charge']>a['draw']/d['eta_charge'])),
                all_power_caps_vary=bool(np.ptp(a['charge'])>.1 and np.ptp(a['discharge'])>.1))
    if n>8:
        up=a['charge'];down=a['discharge'];ep=d['eta_charge'];em=d['eta_discharge']
        bases=np.array([-down,up,(up-down)/2]);reserves=np.array([up*0,up*0,(up+down)/2])
        best=np.argmin(bases*a['buy']-reserves*a['premium'],axis=0);period=np.arange(n)
        b=bases[best,period];r=reserves[best,period];m=np.maximum(ep*r,r/em-(1/em-ep)*b)
        net=np.cumsum(d['dt']*(ep*b-a['draw']))
        fraction=g/w
        checks['price_only_schedule_violates_battery']=bool(np.any(d['initial_lo']+net-d['dt']*fraction*np.cumsum(m)<d['lower']) or
                np.any(d['initial_hi']+net+d['dt']*fraction*ep*np.cumsum(r)>d['upper']))
    return checks


def layout(n):
    k,j=np.tril_indices(n);q=len(k)
    lengths=[n]*4+[1]+[q]*4+[n]*4
    ends=np.cumsum([0,*lengths])
    ids=[np.arange(a,b,dtype='i4') for a,b in zip(ends,ends[1:])]
    return k.astype('i4'),j.astype('i4'),ids


def build(env,d,a):
    n=len(a['draw']);k,j,ids=layout(n);b,r,m,net,z,lp,lm,tp,tm,elp,elm,etp,etm=ids
    total=etm[-1]+1;rr=[];cc=[];vv=[];rhs=[];senses=[];offset=0
    def block(count,sense,bounds,terms):
        nonlocal offset
        for rows,cols,v in terms:
            rows,cols,v=np.broadcast_arrays(rows,cols,v)
            rr.append((rows+offset).astype('i4'));cc.append(cols.astype('i4',copy=False));vv.append(v.astype(float))
        rhs.append(np.broadcast_to(bounds,count));senses.append(np.full(count,sense));offset+=count
    ix=np.arange(n,dtype='i4');pair=np.arange(len(k),dtype='i4')
    dt,ep,em=d['dt'],d['eta_charge'],d['eta_discharge']
    block(n,b'<',a['charge'],[(ix,r,1),(ix,b,1)])
    block(n,b'<',a['discharge'],[(ix,r,1),(ix,b,-1)])
    block(n,b'<',0,[(ix,r,ep),(ix,m,-1)])
    block(n,b'<',0,[(ix,r,1/em),(ix,b,ep-1/em),(ix,m,-1)])
    block(n,b'=',-dt*a['draw'],[(ix,net,1),(ix[1:],net[:-1],-1),(ix,b,-dt*ep)])
    # The dual covering row at l uses theta[l:min(k,l+window-1)].
    for sign,envelope,factor,lam,theta,terminal_lam,terminal_theta in (
        (1,r,ep,lp,tp,elp,etp),(-1,m,1,lm,tm,elm,etm)):
        limit=d['upper']-d['initial_hi'] if sign==1 else d['initial_lo']-d['lower']
        block(n,b'<',limit,[(ix,net,sign),(k,lam,dt),(k,theta,dt*d['state_budget_steps'])])
        terms=[(pair,envelope[j],factor),(pair,lam,-1)]
        for lag in range(d['state_window']):
            keep=pair[j+lag<=k];terms.append((keep,theta[keep+lag],-1))
        block(len(k),b'<',0,terms)
        terms=[(ix,envelope,factor),(ix,terminal_lam,-1)]
        for lag in range(d['terminal_window']):
            keep=ix[:n-lag];terms.append((keep,terminal_theta[keep+lag],-1))
        block(n,b'<',0,terms)
        weight=d['terminal_over'] if sign==1 else d['terminal_under']
        initial=d['initial_hi'] if sign==1 else d['initial_lo']
        block(1,b'<',weight*sign*(d['terminal_target']-initial),[
            (0,net[-1],weight*sign),(0,z,-1),(0,terminal_lam,weight*dt),
            (0,terminal_theta,weight*dt*d['terminal_budget_steps'])])
    matrix=sparse.coo_matrix((np.concatenate([v.ravel() for v in vv]),
        (np.concatenate([i.ravel() for i in rr]),np.concatenate([i.ravel() for i in cc]))),shape=(offset,total))
    cost=np.zeros(total);cost[b]=a['buy'];cost[r]=-a['premium'];cost[z]=1
    lower=np.zeros(total);lower[b]=-a['discharge'];lower[net]=-1e100
    model=csc_model(env,matrix,cost,np.concatenate(senses),np.concatenate(rhs),np.full(total,b'C'),lb=lower)
    model.Params.Method=1
    names=('base','reserve','envelope','net','penalty','upper_lambda','lower_lambda','upper_theta','lower_theta',
           'end_upper_lambda','end_lower_lambda','end_upper_theta','end_lower_theta')
    return model,None,lambda raw:{key:raw[col] for key,col in zip(names,ids)}


def verify(d,a,s):
    b,r,m,net,z=(s[key] for key in ('base','reserve','envelope','net','penalty'));n=len(b);dt=d['dt'];ep=d['eta_charge'];em=d['eta_discharge']
    peak=0.
    def check(values):
        nonlocal peak
        peak=max(peak,float(np.max(values,initial=0.)))
    check(-r);check(-m);check(-z);check(b+r-a['charge']);check(r-b-a['discharge']);check(ep*r-m);check(r/em-(1/em-ep)*b-m)
    check(np.abs(np.cumsum(dt*(ep*b-a['draw']))-net))
    def support(weights,lam,theta,window,budget):
        check(-lam);check(-theta);cs=np.r_[0,np.cumsum(theta)]
        start=np.arange(len(weights));end=np.minimum(start+window,len(weights))
        check(weights-lam-(cs[end]-cs[start]))
        return dt*(lam.sum()+budget*theta.sum())
    for side,weights,sign in [('upper',ep*r,1),('lower',m,-1)]:
        limit=d['upper']-d['initial_hi'] if sign==1 else d['initial_lo']-d['lower']
        idx=0
        for k in range(n):
            hi=idx+k+1
            worst=support(weights[:k+1],s[side+'_lambda'][idx:hi],s[side+'_theta'][idx:hi],d['state_window'],d['state_budget_steps'])
            check(sign*net[k]+worst-limit);idx=hi
        worst=support(weights,s['end_'+side+'_lambda'],s['end_'+side+'_theta'],d['terminal_window'],d['terminal_budget_steps'])
        origin=d['initial_hi'] if sign==1 else d['initial_lo'];rate=d['terminal_over'] if sign==1 else d['terminal_under']
        check(rate*(sign*(origin+net[-1]-d['terminal_target'])+worst)-z)
    return dict(passed=bool(peak<2e-5),max_violation=peak,objective=float(a['buy']@b-a['premium']@r+z[0]))
