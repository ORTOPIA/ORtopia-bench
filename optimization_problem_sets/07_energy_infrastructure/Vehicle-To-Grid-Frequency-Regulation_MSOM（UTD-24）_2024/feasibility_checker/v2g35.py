"""P0035 registered large-instance feasibility checks."""

import numpy as np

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
