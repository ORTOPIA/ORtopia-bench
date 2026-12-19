from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
from replay import require
spec = spec_from_file_location("instance_model", Path(__file__).resolve().parents[1] / "generator.py")
generator = module_from_spec(spec)
spec.loader.exec_module(generator)

"""P0441 registered large-instance feasibility checks."""

import numpy as np
from scipy import sparse

def regions(labels):
    return sparse.csr_matrix((np.ones(len(labels)), (labels, np.arange(len(labels)))),
                             shape=(int(labels.max())+1, len(labels)))

def response(a, rate):
    return generator.response(a,rate)

def _original(d,a,sol):
    r=sol['rate']
    p,q,s,b=response(a,r)
    tol=3e-5
    equal=all(np.allclose(sol[k],v,atol=tol,rtol=1e-5) for k,v in zip(('price','quantity','sales','bill'),(p,q,s,b)))
    fund=regions(a['territory'])@b
    use=regions(a['depot'])@q
    ok=(np.min(r)>=-tol and np.max(r-a['cost'])<=tol and b.sum()<=d['national_budget']*(1+1e-6)+tol
        and np.all(fund<=a['area_funds']*(1+1e-6)+tol) and np.all(use<=a['storage']*(1+1e-6)+tol))
    return dict(passed=bool(ok and equal),objective=float(s.sum()))

def verify(d,a,s,instance,scratch):
    require(all(s[key].shape == a["cost"].shape for key in ("rate","price","quantity","sales","bill")), "Incomplete subsidy schedule")
    report = _original(d,a,s)
    if not report.get("passed"):
        return dict(passed=False, category="rejected", objective=None, reason="Generated constraints failed")
    return dict(passed=True, category="verified", objective=float(report["objective"]), feasibility_passed=True,
                verification_scope="generated_instance")
