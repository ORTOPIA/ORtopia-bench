"""P0455 registered large-instance feasibility checks."""

import numpy as np

def forecast(a):return (a['terminal_low']+a['terminal_high'])*.5

def verify(d,a,s):
    w=s['price'];lam=float(s['multiplier']);p=a['probability'];c=d['cost']
    q=np.maximum(forecast(a)-w*(1+lam),0)/(2*d['xi'])
    spend=float(np.dot(p,w*q));tol=1e-5
    ok=bool(w.min()>=-tol and lam>=-tol and np.allclose(q,s['quantity'],atol=tol,rtol=1e-6) and spend<=d['budget']+tol and abs(spend-float(s['expected_spend']))<=tol)
    return dict(passed=ok,objective=float(np.dot(p,(w-c)*q)),expected_wholesale_payments=spend)
