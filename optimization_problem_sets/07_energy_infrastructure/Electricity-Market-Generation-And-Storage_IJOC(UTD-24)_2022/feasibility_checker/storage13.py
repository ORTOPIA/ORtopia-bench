"""P0013 registered large-instance feasibility checks."""

import numpy as np

def probabilities(d,a):
    p=np.ones(len(a['stage'])); branch=a['branch']
    for t in range(d['periods']-1):
        h=np.arange(2**t-1,2**(t+1)-1)
        p[2*h+1]=p[h]*branch[h]
        p[2*h+2]=p[h]*(1-branch[h])
    return p

def verify(d,a,s):
    y=s['on'];u=s['start'];x=s['generation'];st=s['storage'];hc=s['charge'];hd=s['discharge'];r=s['real_time'];day=s['day']
    t=a['stage'];n=len(t);par=(np.arange(1,n)-1)//2
    yp=np.r_[0,y[par]];xp=np.r_[0,x[par]];sp=np.r_[0,st[par]]
    tol=2e-5
    ok=(np.allclose(y,np.rint(y),atol=1e-6,rtol=0) and np.all((y>=-tol)&(y<=1+tol))
        and np.allclose(u,np.maximum(0,y-yp),atol=tol,rtol=0)
        and np.all((x>=d['min_output']*y-tol)&(x<=d['max_output']*y+tol))
        and np.all(x-xp<=d['ramp']*yp+d['start_ramp']*(1-yp)+tol)
        and np.all(xp-x<=d['ramp']*y+d['start_ramp']*(1-y)+tol)
        and np.all((hc>=-tol)&(hc<=d['charge_limit']+tol)) and np.all((hd>=-tol)&(hd<=d['discharge_limit']+tol))
        and np.all((st>=-tol)&(st<=d['capacity']+tol)) and np.all(st[t==t.max()]>=d['end_floor']-tol)
        and np.allclose(st,sp+d['efficiency_in']*hc-hd/d['efficiency_out'],rtol=0,atol=tol)
        and min(day.min(),r.min())>=-tol and np.allclose(day[t]+r,x+a['wind']-hc+hd,rtol=0,atol=tol))
    for k in range(1,max(d['up'],d['down'])):
        leaf=np.arange(2**k-1,n);anc=(leaf+1)//2**k-1
        if k<d['up']:ok &= bool(np.all(y[leaf]+tol>=u[anc]))
        if k<d['down']:ok &= bool(np.all(1-y[leaf]+tol>=np.maximum(0,yp-y)[anc]))
    fuel=np.interp(x,a['knot'],a['fuel']);ok &= bool(np.all(s['fuel']+tol>=fuel))
    incomes=a['spot']*r-d['start_cost']*u-d['stop_cost']*np.maximum(0,yp-y)-fuel-d['charge_fee']*hc-d['discharge_fee']*hd
    return dict(passed=bool(ok),objective=float(a['day_ahead']@day+probabilities(d,a)@incomes))
