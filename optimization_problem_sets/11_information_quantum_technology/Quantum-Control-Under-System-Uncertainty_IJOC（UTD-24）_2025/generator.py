#!/usr/bin/env python3
"""P0056: generate instances, solve them, and check feasibility.

All generation, optimization and validation functions are defined in this file.
Run ``python generator.py --help`` for scale, seed and output options.
Instance construction data and reference results are embedded below.
Install the third-party libraries imported by the model and configure Gurobi.
"""
from __future__ import annotations

import builtins as _builtins
import copy as _copy
import importlib.machinery as _machinery
import importlib.util as _import_util
from pathlib import Path as _Path
import subprocess as _subprocess
import sys as _sys
import types as _types

_SCRIPT = _Path(__file__).resolve()
_ROOT = _SCRIPT.parent
_PROBLEM_ID = 'P0056'
_SOURCE_MANIFEST = {'id': 'P0056', 'solver': 'solver_code/solver_repaired.py'}
_MODULES = {}


# Embedded instance and reference-solution data are decoded on demand in memory.
def embedded_data_keys():
    """Return the available instance and reference-result keys."""
    return tuple(_EMBEDDED_DATA)


def embedded_data_bytes(key):
    """Read the original bytes of one embedded data record."""
    import base64
    import zlib
    key = str(key).replace('\\', '/')
    if key not in _EMBEDDED_DATA:
        raise KeyError(f'Unknown embedded data key: {key}')
    return zlib.decompress(base64.b85decode(_EMBEDDED_DATA[key]))


def embedded_data_json(key):
    """Return a fresh JSON object for instance construction or reference checks."""
    import gzip
    import json
    raw = embedded_data_bytes(key)
    if str(key).endswith('.gz'):
        raw = gzip.decompress(raw)
    return json.loads(raw.decode('utf-8-sig'))


def _template_files(directory, pattern='*.json'):
    from fnmatch import fnmatchcase
    prefix = str(directory).strip('/') + '/'
    return sorted(key for key in _EMBEDDED_DATA
                  if key.startswith(prefix) and '/' not in key[len(prefix):]
                  and fnmatchcase(key[len(prefix):], pattern))




def _source_manifest():
    return _copy.deepcopy(_SOURCE_MANIFEST)


def _component_key(path):
    """Resolve an in-file component by its logical source name."""
    path = _Path(path)
    try:
        key = path.resolve().relative_to(_ROOT).as_posix()
    except ValueError:
        key = path.as_posix()
    if key in _COMPONENTS:
        return key
    candidates = [key for key in _COMPONENTS if _Path(key).name == path.name]
    if len(candidates) == 1:
        return candidates[0]
    raise ImportError(f'Unknown in-file component: {path}')


def _local_import(name, globals=None, locals=None, fromlist=(), level=0):
    """Resolve project functions here; use installed packages for external imports."""
    current = (globals or {}).get('_component_key_value', 'generator.py')
    filename = name.replace('.', '/') + '.py'
    candidates = [str(_Path(current).parent / filename).replace('\\', '/'),
                  'solver_code/' + filename, 'solver_code/generator_support/' + filename,
                  '_shared/' + filename]
    for key in candidates:
        if key in _COMPONENTS:
            if key not in _MODULES:
                _load_component(key, name)
            module = _MODULES[key]
            _sys.modules[name] = module
            return module
    return _builtins.__import__(name, globals, locals, fromlist, level)


def _initialize_component(module, key):
    """Initialize the ordinary Python definitions below in a separate namespace."""
    module.__file__ = str(_SCRIPT if key == 'generator.py' else _ROOT / key)
    module.__dict__.update(
        _component_key_value=key, _inline_spec=_inline_spec,
        _source_manifest=_source_manifest, _ROOT=_ROOT, _SCRIPT=_SCRIPT,
        _PROBLEM_ID=_PROBLEM_ID, _inline_subprocess_run=_inline_subprocess_run,
        _inline_subprocess_popen=_inline_subprocess_popen,
        _template_json=embedded_data_json, _template_files=_template_files)
    module.__dict__['__builtins__'] = dict(vars(_builtins), __import__=_local_import)
    _MODULES[key] = module
    _sys.modules[module.__name__] = module
    body = _COMPONENTS[key]
    _types.FunctionType(body.__code__, module.__dict__)()
    return module


class _InlineLoader:
    def __init__(self, key):
        self.key = key

    def create_module(self, spec):
        return None

    def exec_module(self, module):
        _initialize_component(module, self.key)


def _inline_spec(name, path, *args, **kwargs):
    return _machinery.ModuleSpec(name, _InlineLoader(_component_key(path)), origin=str(_SCRIPT))


def _load_component(key, name=None):
    name = name or '_inline_' + key.replace('/', '_').replace('.', '_')
    spec = _inline_spec(name, _ROOT / key)
    module = _import_util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _same_file_command(command):
    """Run solver workers through this same file, preserving process time limits."""
    if isinstance(command, (list, tuple)):
        command = list(command)
        for i, value in enumerate(command[1:], 1):
            if str(value).endswith('.py'):
                key = _component_key(value)
                return command[:i] + [str(_SCRIPT), '--_component', key] + command[i+1:]
    return command


def _inline_subprocess_run(command, *args, **kwargs):
    return _subprocess.run(_same_file_command(command), *args, **kwargs)


def _inline_subprocess_popen(command, *args, **kwargs):
    return _subprocess.Popen(_same_file_command(command), *args, **kwargs)


# ========================================================================
# generator.py: complete in-file implementation
# ========================================================================
def _define_generator():
    global Path, __doc__, encode, expm, generate, minimize, np, problem_id, problem_root, solve
    global solver_path, suite, sys
    from pathlib import Path
    import sys
    pass
    from source_paths import problem_root, problem_id, solver_path
    __doc__ = """Euler quantum control under finite scenarios. --size is the number of pulses/time steps."""
    from pathlib import Path
    import sys
    import numpy as np
    from scipy.linalg import expm
    from scipy.optimize import minimize
    from policy_suite import suite

    def encode(a):return [[{'real':float(z.real),'imag':float(z.imag)} for z in row] for row in a]
    def pulse_instance(n,r):
        import numpy as np
        from scipy.linalg import expm
        if n<2:raise ValueError("At least two contiguous control intervals are required")
        pauli=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])
        strength=np.asarray([r.uniform(.65,1.3),r.uniform(.65,1.3),r.uniform(.4,.85)])
        span=r.uniform(2.8,4.2);target=np.eye(2,dtype=complex)
        for j in range(4):
            u=r.uniform(.15,.85)
            h=strength[2]*pauli[2]+u*strength[0]*pauli[0]+(1-u)*strength[1]*pauli[1]
            target=expm(-1j*span*h/4)@target
        def encode(a):return [[dict(real=float(z.real),imag=float(z.imag)) for z in row] for row in a]
        d=dict(T=n,Delta_t=span/n,alpha=.55,eta=.43,theta=r.uniform(.025,.12),p=[.25,.35,.4],completion_seed=r.getrandbits(44),
               X_init=encode(np.eye(2)),X_targ=encode(target),pulse_grid=dict(encoding="time-resolved-pauli-v1",
               scenario_offsets=[[r.uniform(-.16,.16) for k in range(3)] for s in range(3)]))
        d["H^(0)"]=encode(strength[2]*pauli[2]);d["H^(j)"]={str(j+1):encode(strength[j]*pauli[j]) for j in range(2)}
        return d,dict(control_rule="two independently bounded drives on every interval; the channel-sum penalty is soft"),dict(total_physical_duration=span)


    def pulse_inputs(d):
        import numpy as np
        def mat(a):return np.array([[complex(z["real"],z["imag"]) for z in row] for row in a])
        pauli=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])
        ids=d["H^(j)"];h=np.array([mat(ids["1"]),mat(ids["2"]),mat(d["H^(0)"])])
        strength=np.einsum("sij,sji->s",h,pauli).real/2
        if set(ids)!={"1","2"} or not np.allclose(h,strength[:,None,None]*pauli,atol=1e-13,rtol=0) or not np.allclose(mat(d["X_init"]),np.eye(2)):
            raise ValueError("Incompatible initial state or Pauli control axes")
        target=mat(d["X_targ"])
        targetq=np.r_[np.trace(target).real/2,(1j*np.einsum("sij,ji->s",pauli,target)/2).real]
        if not np.allclose(target,targetq[0]*np.eye(2)-1j*np.einsum("i,ijk->jk",targetq[1:],pauli),atol=1e-11):raise ValueError("Target gate outside the real Pauli representation")
        p=np.asarray(d["p"],float);off=np.asarray(d["pulse_grid"]["scenario_offsets"],float)
        if p.shape!=(3,) or off.shape!=(3,3) or (p<=0).any() or not np.isclose(p.sum(),1.) or not 0<d["eta"]<=1 or not 0<=d["alpha"]<=1 or d["theta"]<0 or d["Delta_t"]<=0:
            raise ValueError("Invalid scenario probabilities, risk or duration")
        return pauli,(1+off)*strength*d["Delta_t"],target,targetq,p


    def pulse_product(a,b):
        import numpy as np
        x=np.empty(np.broadcast_shapes(a.shape,b.shape),float)
        x[...,0]=a[...,0]*b[...,0]-np.sum(a[...,1:]*b[...,1:],axis=-1)
        x[...,1:]=a[...,:1]*b[...,1:]+b[...,:1]*a[...,1:]+np.cross(a[...,1:],b[...,1:])
        return x


    def pulse_tree(u,step):
        import numpy as np
        a=np.ones((u.shape[1],4))
        a[:,1]=u[0]*step[0];a[:,2]=u[1]*step[1];a[:,3]=step[2]
        levels=[a]
        while len(a)>1:
            m=len(a)//2;b=pulse_product(a[1:2*m:2],a[:2*m:2])
            a=np.vstack((b,a[-1:])) if len(a)%2 else b
            levels.append(a)
        return levels


    def pulse_pullback(levels,adj):
        import numpy as np
        conj=np.array([1.,-1.,-1.,-1.]);a=np.asarray(adj).reshape(1,4)
        for prev in reversed(levels[:-1]):
            m=len(prev)//2;new=np.empty_like(prev)
            new[1:2*m:2]=pulse_product(a[:m],prev[:2*m:2]*conj)
            new[:2*m:2]=pulse_product(prev[1:2*m:2]*conj,a[:m])
            if len(prev)%2:new[-1]=a[-1]
            a=new
        return a


    def pulse_risk(d,loss):
        import numpy as np
        p=np.asarray(d["p"]);order=np.argsort(-loss,kind="stable");left=d["eta"]-(np.cumsum(p[order])-p[order])
        weights=np.zeros(len(p));weights[order]=np.minimum(p[order],np.maximum(left,0))/d["eta"]
        active=order[np.flatnonzero(weights[order]>0)[-1]]
        tau=float(loss[active]);excess=np.maximum(loss-tau,0);risk=tau+p@excess/d["eta"]
        return tau,excess,float(risk),d["alpha"]*p+(1-d["alpha"])*weights


    def pulse_eval(d,u,inputs):
        import numpy as np
        pauli,steps,target,tq,p=inputs
        trees=[pulse_tree(u,s) for s in steps];overlap=np.array([l[-1][0]@tq for l in trees]);loss=1-abs(overlap)
        tau,excess,risk,weight=pulse_risk(d,loss)
        mismatch=u.sum(axis=0)-1.;value=d["alpha"]*(p@loss)+(1-d["alpha"])*risk+d["theta"]*(mismatch@mismatch)
        grad=np.tile(2*d["theta"]*mismatch,(2,1))
        for tree,s,sgn,ws in zip(trees,steps,np.sign(overlap),weight):
            v=pulse_pullback(tree,-ws*sgn*tq)
            grad[0]+=s[0]*v[:,1];grad[1]+=s[1]*v[:,2]
        return float(value),grad.ravel(),tau,excess,loss


    def pulse_pack(u):
        import numpy as np,zlib,base64
        return dict(encoding="f64-zlib",values=base64.b64encode(zlib.compress(np.asarray(u,"<f8").tobytes(),2)).decode("ascii"))


    def pulse_control(d,sol):
        import numpy as np,zlib,base64
        n=d["T"];supplied=sol.get("pulse_schedule")
        if supplied is None:return np.asarray(sol["control"],float)
        if supplied["encoding"]!="f64-zlib":raise ValueError("Unknown pulse sequence encoding")
        dec=zlib.decompressobj();raw=dec.decompress(base64.b64decode(supplied["values"],validate=True),16*n+1)
        if len(raw)!=16*n or not dec.eof or dec.unconsumed_tail or dec.unused_data:raise ValueError("Incomplete pulse sequence or trailing data")
        return np.frombuffer(raw,dtype="<f8").reshape(2,n)


    def pulse_check(d,sol,tol=2e-6):
        import numpy as np
        u=pulse_control(d,sol);n=d["T"]
        if u.shape!=(2,n) or not np.isfinite(u).all() or min(u.ravel())<-1e-8 or max(u.ravel())>1+1e-8:return dict(passed=False,reason="Pulse amplitude outside [0,1] or incorrect sequence dimensions")
        pauli,steps,target,_,p=pulse_inputs(d);loss=[]
        # Independently propagate ordinary complex Euler matrices, in temporal order.
        for sx,sy,sz in steps:
            mat=np.empty((n,2,2),complex)
            mat[:,0,0]=1.-1j*sz;mat[:,1,1]=1.+1j*sz;mat[:,0,1]=-1j*sx*u[0]-sy*u[1];mat[:,1,0]=-1j*sx*u[0]+sy*u[1]
            while len(mat)>1:
                k=len(mat)//2;pair=mat[1:2*k:2]@mat[:2*k:2]
                mat=np.concatenate((pair,mat[-1:])) if len(mat)%2 else pair
            loss.append(1-abs(np.trace(target.conj().T@mat[0]))/2)
        loss=np.asarray(loss);tau=float(sol["risk_threshold"]);r=np.asarray(sol["risk_excess"],float)
        if r.shape!=p.shape or not np.isfinite(r).all() or not np.isfinite(tau):return dict(passed=False,reason="Invalid submitted risk threshold or excess")
        delta=u.sum(axis=0)-1;value=float(d["alpha"]*(p@loss)+(1-d["alpha"])*(tau+p@r/d["eta"])+d["theta"]*(delta@delta))
        claimed=float(sol.get("objective_value",sol.get("objective")))
        err=max(float((-r).max()),float((loss-tau-r).max()),abs(claimed-value))
        return dict(passed=bool(np.isfinite(claimed) and err<=tol),max_violation=err,objective_recomputed=value,scenario_losses=loss.tolist(),
                    variables_lower_bound=2*n+8*len(p)*n,constraints_lower_bound=8*len(p)*n,
                    method="All submitted control bounds, each complex Euler product, the three scenario trace losses and CVaR epigraph were independently evaluated.")


    def pulse_solve(d,limit=3600):
        import numpy as np,time,os
        from scipy.optimize import minimize,Bounds
        begin=time.monotonic();deadline=min(begin+min(3600,limit),float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
        n=d["T"];inputs=pulse_inputs(d);rng=np.random.default_rng(d["completion_seed"])
        best=[float("inf"),None,None,None];records=[];calls=0
        def fun(x):
            nonlocal calls
            if time.monotonic()>deadline-3 and best[1] is not None:raise TimeoutError
            value,g,tau,r,_=pulse_eval(d,x.reshape(2,n),inputs);calls+=1
            if value<best[0]:best[:]=[value,x.copy(),tau,r.copy()]
            return value,g
        for k in range(2):
            start=np.full(2*n,.5) if k==0 else rng.uniform(.15,.85,2*n)
            try:
                opt=minimize(fun,start,jac=True,method="L-BFGS-B",bounds=Bounds(np.zeros(2*n),np.ones(2*n)),options=dict(maxiter=45,ftol=1e-10))
                records.append(dict(start=k,iterations=int(opt.nit),objective=float(opt.fun),reason=str(opt.message)))
            except TimeoutError:
                records.append(dict(start=k,reason="wall-clock limit"));break
        value,x,tau,r=best;u=x.reshape(2,n)
        sol=dict(status="feasible_local_solution",global_optimality_proved=False,pulse_schedule=pulse_pack(u),objective_value=value,risk_threshold=tau,
                 risk_excess=r.tolist(),solver_metadata=dict(raw_status="local_search",solver_seconds=time.monotonic()-begin,
                 actual_counts=dict(variables=2*n,constraints=0),reduced_model=dict(variables=2*n,constraints=0,box_bounds=2*n),
                 search="SciPy L-BFGS-B with exact Euler reverse derivatives",search_runs=records,evaluations=calls,
                 source_variables=(2+8*len(d["p"]))*n+1+len(d["p"]),source_constraints=8*len(d["p"])*n+len(d["p"])))
        sol["validation"]=pulse_check(d,sol)
        if not sol["validation"]["passed"]:raise ValueError(sol["validation"])
        return sol

    def generate(n,r,scenarios=None,long_train=False):
        if long_train:return pulse_instance(n,r)
        if n<2:raise ValueError('at least two time steps')
        X=np.eye(2,dtype=complex);dt=.15; S=n if scenarios is None else scenarios;H=[np.array([[1,0],[0,-1]])*r.uniform(.4,.85),np.array([[0,1],[1,0]])*r.uniform(.65,1.3),np.array([[0,-1j],[1j,0]])*r.uniform(.65,1.3)]
        u=np.array([[r.uniform(.12,.88) for k in range(n)]]);u=np.vstack([u,1-u]);target=X.copy()
        for k in range(n):target=expm(-1j*dt*(H[0]+u[0,k]*H[1]+u[1,k]*H[2]))@target
        noise=lambda:[[r.uniform(-.18,.18) for k in range(n)] for s in range(S)]
        d={'T':n,'Delta_t':dt,'alpha':.55,'eta':.43,'theta':r.uniform(.025,.12),'p':[1/S]*S,'H^(0)':encode(H[0]),'H^(j)':{'1':encode(H[1]),'2':encode(H[2])},'xi_0':noise(),'xi':{'1':noise(),'2':noise()},'X_init':encode(X),'X_targ':encode(target),'completion_seed':r.randrange(10000000)}
        return d,{'control':u.tolist(),'state_completion':'Euler recurrence M3 applied in each scenario','risk_completion':'Choose an optimal CVaR breakpoint and r=max(0,loss-zeta).'}, {'excluded_control':1.01,'control_upper_violation':.01,'pulse_sum_penalty_is_soft':True,'noise_scenarios':S}
    def solve(mod,d,witness):
        if "pulse_grid" in d:return pulse_solve(d,d.get("solve_limit",3600))
        import time
        started=time.monotonic();deadline=started+3600
        # Batch scenario dynamics, then independently recheck with the native real/imag checker.
        T=d['T'];S=len(d['p']);p=np.asarray(d['p']);eye=np.eye(2)
        H0=mod.matrix(d['H^(0)']);Hs=[mod.matrix(v) for v in d['H^(j)'].values()]
        base=(1+np.asarray(d['xi_0'])[:,:,None,None])*H0
        coeff=[(1+np.asarray(d['xi'][str(j+1)])[:,:,None,None])*H for j,H in enumerate(Hs)]
        X0=mod.matrix(d['X_init']);tar=mod.matrix(d['X_targ'])
        def simulate(flat,full=False):
            u=flat.reshape(2,T);H=base+sum(c*u[j][None,:,None,None] for j,c in enumerate(coeff))
            X=np.broadcast_to(X0,(S,2,2));hist=[X]
            for k in range(T):
                X=(eye-1j*d['Delta_t']*H[:,k])@X
                if full:hist.append(X)
            losses=1-np.abs(np.einsum('ij,sij->s',tar.conj(),X))/2
            excess=np.maximum(0,losses[None,:]-losses[:,None]); cv=losses+excess@p/d['eta'];k=int(np.argmin(cv))
            pen=float(sum((u.sum(axis=0)-1)**2)); value=float(d['alpha']*(p@losses)+(1-d['alpha'])*cv[k]+d['theta']*pen)
            if not full:return value
            return dict(status='feasible_local_solution',global_optimality_proved=False,objective_value=value,control=u.tolist(),scenario_losses=losses.tolist(),risk_threshold=float(losses[k]),risk_excess=excess[k].tolist(),CVaR=float(cv[k]),SOS1_penalty=pen,states=[[mod.encoded(a[s]) for a in hist] for s in range(S)])
        def objective_gradient(flat):
            # Reverse differentiation of the same Euler products and CVaR objective.
            u = flat.reshape(2, T)
            dynamics = eye - 1j * d['Delta_t'] * (base + sum(c * u[j][None, :, None, None] for j, c in enumerate(coeff)))
            history = [np.broadcast_to(X0, (S, 2, 2))]
            for k in range(T):
                history.append(dynamics[:, k] @ history[-1])
            z = np.einsum('ij,sij->s', tar.conj(), history[-1])
            losses = 1 - abs(z) / 2
            order = np.argsort(-losses, kind='stable')
            sorted_p = p[order]
            remaining = d['eta'] - (np.cumsum(sorted_p) - sorted_p)
            tail = np.zeros(S)
            tail[order] = np.clip(remaining, 0, sorted_p) / d['eta']
            weights = d['alpha'] * p + (1 - d['alpha']) * tail
            mismatch = u.sum(axis=0) - 1
            objective = weights @ losses + d['theta'] * (mismatch @ mismatch)
            phase = np.divide(z.conj(), abs(z), out=np.zeros_like(z), where=(abs(z) > 0))
            adjoint = (-weights * phase / 2)[:, None, None] * tar.conj()
            gradient = np.empty_like(u)
            for k in reversed(range(T)):
                for j, c in enumerate(coeff):
                    deriv = (-1j * d['Delta_t'] * c[:, k]) @ history[k]
                    gradient[j, k] = np.einsum('sij,sij->', adjoint, deriv).real + 2*d['theta']*mismatch[k]
                adjoint = np.swapaxes(dynamics[:, k], 1, 2) @ adjoint
            return float(objective), gradient.ravel()

        rng=np.random.default_rng(d['completion_seed'])
        starts=[np.full(2*T,.5),rng.uniform(.15,.85,2*T)];best=min(starts,key=simulate)
        timed_out=False
        def budget(candidate):
            nonlocal best
            if time.monotonic()>=deadline:raise TimeoutError
        for x in starts:
            if time.monotonic()>=deadline:
                timed_out=True
                break
            try:
                if S*T >= 10000:
                    res=minimize(objective_gradient,x,jac=True,callback=budget,bounds=[(0,1)]*(2*T),method='L-BFGS-B',options={'maxiter':45,'ftol':1e-10})
                else:
                    res=minimize(simulate,x,callback=budget,bounds=[(0,1)]*(2*T),method='L-BFGS-B',options={'maxiter':45,'ftol':1e-10})
            except TimeoutError:
                timed_out=True
                break
            if res.fun<simulate(best):best=res.x
        sol=simulate(best,True);sol['validation']=mod.independent_certificate(d,sol);assert sol['validation']['passed']
        sol['timing']={'total_solve_limit_seconds':3600,'elapsed_seconds':time.monotonic()-started,
                       'termination':'time_limit' if timed_out else 'original_finite_multistart_search_completed'}
        return sol
    if __name__=='__main__':suite(__file__,dict(small=2,medium=4,large=64),generate,solve)



# ========================================================================
# _shared/policy_suite.py: complete in-file implementation
# ========================================================================
def _define__shared_policy_suite():
    global Path, __doc__, argparse, hashlib, importlib, json, problem_id, problem_root, random, save
    global solver_path, suite, sys
    from source_paths import problem_root, problem_id, solver_path
    __doc__ = """Common entrypoint for native witness-first benchmark generators."""
    import argparse
    import hashlib
    import importlib.util
    import json
    from pathlib import Path
    import random
    import sys

    def save(path, value, compact=False):
        fmt = {"separators": (",", ":")} if compact else {"indent": 2}
        payload = (json.dumps(value, ensure_ascii=False, allow_nan=False, **fmt) + "\n").encode("utf8")
        path.write_bytes(payload)
        return hashlib.sha256(payload).hexdigest()

    def suite(file, sizes, generate, solve=None):
        here = Path(file).resolve().parent
        pid = problem_id(here)
        ap = argparse.ArgumentParser(description=generate.__doc__)
        ap.add_argument("--suite", action="store_true")
        ap.add_argument("--scale", choices=sizes, default="small")
        ap.add_argument("--size", type=int)
        ap.add_argument("--pulse-train",action="store_true",help="Use --size independently adjustable time intervals for the two shared drives")
        ap.add_argument("--time-limit",type=float,default=3600)
        ap.add_argument("--scenarios", type=int, help="number of samples sharing the same pulse sequence")
        ap.add_argument("--seed", type=int, default=int(pid[1:])*1000+1)
        ap.add_argument("--out", type=Path)
        ap.add_argument("--source", type=Path, default=here)
        a = ap.parse_args()
        if a.scenarios is not None and (a.scenarios < 1 or a.suite):
            ap.error("--scenarios requires a positive count for one case")
        if a.suite and a.size is not None:
            ap.error("Use --size for a single instance.")
        manifest = _source_manifest()
        f = a.source / manifest['solver']
        provenance = {'generator_sha256': hashlib.sha256(_SCRIPT.read_bytes()).hexdigest()}
        pass
        sys.dont_write_bytecode = True
        spec = _inline_spec("native_solver", f)
        mod = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = mod
        spec.loader.exec_module(mod)
        scales = ['small']*3 + ['medium']*4 + ['large']*3 if a.suite else [a.scale]
        root = a.out or here/'data_instances/generated'
        for idx, scale in enumerate(scales):
            n = sizes[scale] if a.size is None else a.size
            scenarios = a.scenarios if a.scenarios is not None else (max(n, (1000000 + 8*n - 1) // (8*n)) if scale == "large" else n)
            if not 0<a.time_limit<=3600:ap.error("--time-limit must be in (0,3600]")
            data,witness,audit=generate(n,random.Random(a.seed+idx),scenarios,a.pulse_train)
            if a.pulse_train:data["solve_limit"]=a.time_limit
            metadata = data.get('metadata', {})
            if pid in ('P0169','P0179','P0208'):
                metadata['source_variable_count_band'] = metadata['size']
                metadata['size'] = scale
            generation_notes = metadata.pop('generation_validation', {})
            metadata.pop('feasible_witness', None)
            if pid == 'P0179':
                metadata['modeling_assumptions'] = generation_notes['assumptions']
            sol = solve(mod,data,witness) if solve else mod.solve(data)
            status = str(sol.get('status','')).lower()
            if status not in ('2','optimal','locallyoptimizedfeasible','feasible','feasible_not_proven_optimal','local_optimum','feasible_local_solution','suboptimal','time_limit','locally_optimized_feasible') or any(sol.get(key,{}).get('passed') is False for key in ('validation','verification')):
                raise ValueError(str(sol)[:850])
            val = sol.get('objective_value',sol.get('objective'))
            if val is None: raise ValueError('Missing primal objective')
            path = root/f'I{idx+1:03d}' if a.suite else root
            path.mkdir(parents=True,exist_ok=True)
            digest=save(path/'instance.json',data,True)
            sol['input_sha256']=digest
            save(path/'solution.json',sol,True)
            save(path/'audit.json',dict(audit,witness=witness,scale=scale,size=n,seed=a.seed+idx,input_sha256=digest,**provenance))
            print(path.name,scale,status,val,flush=True)



# ========================================================================
# _shared/source_paths.py: complete in-file implementation
# ========================================================================
def _define__shared_source_paths():
    global Path, ROOT, problem_id, problem_root, solver_path
    from pathlib import Path
    ROOT = _ROOT / "_shared"
    def problem_root(problem):
        return _ROOT
    def problem_id(folder):
        return _PROBLEM_ID
    def solver_path(problem):
        return _ROOT / _source_manifest()["solver"]


# ========================================================================
# solver_code/solver_repaired.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver_repaired():
    global Path, _THREAD_LIMIT, __doc__, answer, argparse, args, encoded, independent_certificate, json, matrix
    global minimize, np, parser, solve, threadpool_limits, time
    __doc__ = """P56 selected M1--M5/M8 Euler relaxation, with explicit CVaR-definition repair.

    The control domain is [0,1]. Unitarity and a state-entry bound are not constraints
    of the selected Euler model. Reported solutions are local feasible solutions,
    not global optima. The 3600-second default is a monotonic computation budget.
    """
    import argparse
    import json
    import time
    from pathlib import Path
    from threadpoolctl import threadpool_limits
    _THREAD_LIMIT = threadpool_limits(limits=2)
    import numpy as np
    from scipy.optimize import minimize

    def matrix(value):
        return np.asarray([[complex(x["real"], x["imag"]) if isinstance(x, dict)
                            else complex(x) for x in row] for row in value])

    def encoded(value):
        return {"real": np.real(value).tolist(), "imag": np.imag(value).tolist()}

    def independent_certificate(d, result):
        """Rebuild dynamics in real/imaginary parts, independently of optimization."""
        u = np.asarray(result["control"], dtype=float)
        J, T, S = len(d["H^(j)"]), int(d["T"]), len(d["p"])
        dimension = len(d["X_init"])
        if u.shape != (J, T) or not np.isfinite(u).all():
            raise ValueError("Every finite control entry is required")
        if len(result["states"]) != S:
            raise ValueError("Every scenario state history is required")
        for history in result["states"]:
            if len(history) != T + 1:
                raise ValueError("Every initial and time-indexed state is required")
            for state in history:
                for component in ("real", "imag"):
                    array = np.asarray(state[component], dtype=float)
                    if array.shape != (dimension, dimension) or not np.isfinite(array).all():
                        raise ValueError("Every finite complex state entry is required")
        for key in ("scenario_losses", "risk_excess"):
            array = np.asarray(result[key], dtype=float)
            if array.shape != (S,) or not np.isfinite(array).all():
                raise ValueError("Every finite scenario risk value is required")
        for key in ("risk_threshold", "CVaR", "SOS1_penalty", "objective_value"):
            if not np.isfinite(float(result[key])):
                raise ValueError("Nonfinite certificate scalar: " + key)
        ids = list(d["H^(j)"])
        T, S = int(d["T"]), len(d["p"])
        p = np.asarray(d["p"], dtype=float)
        target, initial = matrix(d["X_targ"]), matrix(d["X_init"])
        H0 = matrix(d["H^(0)"])
        controls = [matrix(d["H^(j)"][j]) for j in ids]
        histories = result["states"]
        losses, residuals, unitarity = [], [], []
        dimension = len(initial)
        residuals.append(float(np.max(np.abs(u - np.clip(u, 0, 1)))))
        for s in range(S):
            real, imag = initial.real.copy(), initial.imag.copy()
            saved = histories[s]
            residuals.append(float(np.max(np.abs(
                real + 1j * imag - (np.asarray(saved[0]["real"]) + 1j * np.asarray(saved[0]["imag"]))))))
            for k in range(T):
                hr = (1 + d["xi_0"][s][k]) * H0.real
                hi = (1 + d["xi_0"][s][k]) * H0.imag
                for j, channel in enumerate(ids):
                    weight = (1 + d["xi"][channel][s][k]) * u[j, k]
                    hr = hr + weight * controls[j].real
                    hi = hi + weight * controls[j].imag
                # (I - i dt (hr+i hi)) (real+i imag)
                next_real = real + d["Delta_t"] * (hi @ real + hr @ imag)
                next_imag = imag + d["Delta_t"] * (hi @ imag - hr @ real)
                real, imag = next_real, next_imag
                recovered = real + 1j * imag
                recorded = np.asarray(saved[k + 1]["real"]) + 1j * np.asarray(saved[k + 1]["imag"])
                residuals.append(float(np.max(np.abs(recovered - recorded))))
                unitarity.append(float(np.max(np.abs(recovered.conj().T @ recovered - np.eye(dimension)))))
            # trace(target^H X) = sum(conj(target_ab) X_ab)
            overlap = sum(np.conj(target[a, b]) * complex(real[a, b], imag[a, b])
                          for a in range(dimension) for b in range(dimension))
            losses.append(float(1 - abs(overlap) / dimension))
        z = float(result["risk_threshold"])
        excess = np.asarray(result["risk_excess"], dtype=float)
        epigraph_violation = max(0.0, float(-excess.min()), float(np.max(np.asarray(losses) - z - excess)))
        threshold_values = [float(v + sum(float(p[s]) * max(losses[s] - v, 0.0)
                                        for s in range(S)) / d["eta"]) for v in losses]
        cvar = min(threshold_values)
        stated_cvar = z + float(p @ excess) / d["eta"]
        penalty = sum((sum(float(u[j, k]) for j in range(len(ids))) - 1) ** 2 for k in range(T))
        objective = d["alpha"] * sum(float(p[s]) * losses[s] for s in range(S)) + (
            1 - d["alpha"]) * cvar + d["theta"] * penalty
        checks = residuals + [epigraph_violation, abs(cvar - stated_cvar),
                             abs(cvar - result["CVaR"]), abs(penalty - result["SOS1_penalty"]),
                             max(abs(losses[s] - result["scenario_losses"][s]) for s in range(S)),
                             abs(objective - result["objective_value"])]
        maximum = max(checks)
        return {"passed": bool(np.isfinite(checks).all() and maximum <= 1e-7),
                "max_residual": maximum,
                "state_and_control_max_residual": max(residuals),
                "CVaR_epigraph_violation": epigraph_violation,
                "objective_recomputed": objective,
                "unitarity_deviation_diagnostic_only": max(unitarity),
                "scope": "M1--M5, M8 Euler continuous model; explicitly repaired finite-scenario CVaR. No unitarity/state-bound constraint invented."}

    def solve(d, time_limit=3600):
        time_limit = 3600.0
        started = time.monotonic()
        deadline = started + float(time_limit)
        ids = list(d["H^(j)"])
        J, T = len(ids), int(d["T"])
        p = np.asarray(d["p"], dtype=float)
        S = len(p)
        if not (0 < d["eta"] <= 1 and 0 <= d["alpha"] <= 1 and d["theta"] >= 0
                and d["Delta_t"] > 0 and np.all(p >= 0) and abs(float(p.sum()) - 1) < 1e-10):
            raise ValueError("Invalid finite-scenario probability, risk, or time parameters.")
        H0 = matrix(d["H^(0)"])
        HJ = [matrix(d["H^(j)"][j]) for j in ids]
        X0, target = matrix(d["X_init"]), matrix(d["X_targ"])
        dim = len(X0)
        xi0 = np.asarray(d["xi_0"])
        xi = np.asarray([d["xi"][j] for j in ids])
        best = [float("inf"), None]
        evaluations = 0

        def simulate(flat):
            u = np.asarray(flat).reshape(J, T)
            states, losses = [], []
            for s in range(S):
                X = X0.copy()
                history = [X.copy()]
                for k in range(T):
                    H = (1 + xi0[s, k]) * H0
                    for j in range(J):
                        H = H + (1 + xi[j, s, k]) * u[j, k] * HJ[j]
                    X = (np.eye(dim) - 1j * d["Delta_t"] * H) @ X
                    history.append(X.copy())
                losses.append(float(1 - abs(np.trace(target.conj().T @ X)) / dim))
                states.append(history)
            losses = np.asarray(losses)
            values = np.asarray([z + p @ np.maximum(losses - z, 0) / d["eta"] for z in losses])
            risk_idx = int(np.argmin(values))
            z, cv = float(losses[risk_idx]), float(values[risk_idx])
            penalty = float(np.sum((u.sum(axis=0) - 1) ** 2))
            objective = float(d["alpha"] * (p @ losses) + (1 - d["alpha"]) * cv + d["theta"] * penalty)
            return objective, losses, cv, penalty, z, states

        class BudgetExpired(Exception):
            pass

        def evaluate(x):
            nonlocal evaluations
            if time.monotonic() >= deadline:
                raise BudgetExpired
            value = simulate(x)[0]
            evaluations += 1
            if value < best[0]:
                best[:] = [value, np.asarray(x).copy()]
            return value

        rng = np.random.default_rng(int(d["completion_seed"]))
        records, exhausted = [], False
        # Always construct a feasible incumbent before attempting local search.
        initial = np.full(J * T, 1 / J)
        initial_value = simulate(initial)[0]
        best[:] = [initial_value, initial.copy()]
        for k in range(6):
            x0 = initial if k == 0 else rng.uniform(0, 1, J * T)
            try:
                opt = minimize(evaluate, x0, method="L-BFGS-B", bounds=[(0, 1)] * (J * T),
                               options={"maxiter": 500, "ftol": 1e-12, "maxls": 50, "gtol": 1e-7})
                records.append({"start": k, "objective": float(opt.fun), "converged": bool(opt.success),
                                "message": str(opt.message), "iterations": int(opt.nit)})
            except BudgetExpired:
                exhausted = True
                records.append({"start": k, "stopped": "monotonic_time_limit"})
                break
        value, losses, cv, penalty, z, states = simulate(best[1])
        result = {"status": "time_limit_feasible" if exhausted else "feasible_local_solution",
                  "objective_value": value, "best_bound": None, "gap": None,
                  "control": best[1].reshape(J, T).tolist(),
                  "scenario_losses": losses.tolist(), "risk_threshold": z,
                  "risk_excess": np.maximum(losses - z, 0).tolist(),
                  "CVaR": cv, "SOS1_penalty": penalty,
                  "states": [[encoded(x) for x in scenario] for scenario in states],
                  "multistart_history": records, "evaluations": evaluations,
                  "time_limit_seconds": float(time_limit), "threads": 2,
                  "global_optimality_proved": False,
                  "runtime": time.monotonic() - started}
        result["validation"] = independent_certificate(d, result)
        if not result["validation"]["passed"]:
            raise ValueError("Full Euler model certificate failed: " + str(result["validation"]))
        return result

    if __name__ == "__main__":
        parser = argparse.ArgumentParser()
        parser.add_argument("--instance", required=True)
        parser.add_argument("--output", required=True)
        parser.add_argument("--time-limit", type=float, default=3600)
        args = parser.parse_args()
        answer = solve(json.loads(Path(args.instance).read_text(encoding="utf-8")), args.time_limit)
        Path(args.output).write_text(json.dumps(answer, ensure_ascii=False, indent=2), encoding="utf-8")



# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'instances/I001/001_large_01.json': (
        'c-rln-EJF45{2&r<Q)WEWdYIXs_N?M&h=jG1MEeBg;&sSghYX38wnQ(5aiwS6=|(GW0M?ac;O%x^+U~Hcb__S>eLK>{ql>Oo7;chetlE#c5naw_-gxbzhy&t'
        'A^S}auik$Du-oAK4cqS@w-1L$JpcP{|6Bg~SH8Ppo6WxNF5Z#bU+%B`kAHtv{`UUr@BZA}{QCTcV}5#kc*P-`@<PYxKKd9%i*{>w2S+{q`0(9s&gFUIZ+9oI'
        '#&MtU+50yy@6MyLZYE$V#fyhX)lx;G_s_7bKYMi0<U67c75xm#>a$IoO2TT=ig{ZG%2a87NTqpq^;>zbItQptMn4>1-9>8~>L%4DS@O{t94_eSMd3-&s_Lcm'
        '+K1Y)tJcvN8`YCK#!$Uz6fK-lyw}=2MvITn9VsZ*%V=7Q6?KSPFBpc?ZHRk!5h<zCT92(pL_>;r<LIV34##<Z`|@siY?i^eS%+hmA0O4Dv|3`+DB}toNCEba'
        'M2uol%tmM&o4o*V?Y(s?(z@7XRBKVyG@t+xmSa;_>BC`w23f{{zA`k+xVM^m%P?F8VU7~oszEb@X@L}7Nd&AkW&?%AtlBur-qKpYb05M9UPV_0XK}`E&ZO*h'
        '$hSGezH0$_2FC?*YMkDSSnZ<BF&41k|IwKi>s!5~2<;SF#F{9-eekmD)FG8N!fn)E+@SbT2`b?o0mOg@=}ewoGz^eQ39GI3ZiXrx6@wAhA{;3ooy%pTIHA$j'
        'a||eSG&<fJd~>*9T`?4Eg>Dgqs}al`g5nm4<dC6PDnSu8I?`5pSg~VQ71WvIT#*Z-7rQJwV|b++RL&L(@X-pC<<%m)yb;1{Wnh+(ZnKVcOEKK61ToZGqt3O_'
        'BgFJN+3&a^qy&-ng0VSj+n_9w111{AUYf0p%#uXioX*rM(Qb2wcUQu2a|XmELhZaNgG3vkQdiU-yQ~2!j(Z;b9?@vT(4p&Sk5PeZmEMD_D|)nOdv*8PTmJAi'
        'E_8_W;x@2+Xh09RG>*IMj>my7R%)yDLT})e@HVCgxr27$=xPcpDQO>YBih<(C$|K}&3YJxHj89!c&EycaUK65g{z{5JA+MzoXFBh0~DzQS}HNUObn_c0VGhN'
        'O4G&Lal?x;gHG4(L`bBr4bU?Ft)$;F9M{8`4DXF9h7WOS(v=z^dULe8_kj{iJL*E5`j;W0+0(T(Xj#H;PG{`Zh<BQIS3+=e0>ULXLFhjyso1I}6lJqNP=fN$'
        'eyrPHp6<&>?*H$5PHHzCBXz)HwD*|p@<}x(qAa#!w`{Ug=<h9<s&_J}YM<@35{Z-s7Q8%z{J|~M42O<<bqqv^hrKU)IR(hjE0Y-cbudVdF)BLTHAa<aQR?JG'
        'N@x%(W`^aoI5mOBD!LX{O1{=HxsD3$2HgPDpe$oq4|n2av<;VzZvrWs&H$%EzdxWpX2ku&`=!4;Ex1{_15+?@D36FV=5r`)xm(!-OG0RNs8K%Koww`UDw<b|'
        'QNE_TlLM?ipZoMk&s$F>c|yV^t>77lq}IyaY;R;@ITy0dptIprD-E{PN>I?p*<3+W(z@Zl0gZpp%|$>3j<i%*YVE{)?s?cr#Pp2O0daEIYM%gB#;DquwWPD0'
        'LpvM_6>?p{S1-NEu&04%C+cI@yYx1j0Sjel0?=~Fwc894+N8qiP_!ssVzzhijS3O}VMu43!>c5LaJC&@T0TLUT~P8~BCD-#nfXQMv+V%^GvT9iSg|=?blgm3'
        'cV`L1ZfEC1>h!!_NU5ud()4<j!34wA%#;>mwCQd#OY)`~zr9U5^<C(-*$&kX(R#nsr0-_OxD+i!AO*nY?5Mk`)0T#kVlu-rB~XalpkJW?&bg%op6$Y_G)w$h'
        't`q7?NublBQs%9-+4WM4>u8pb8rlB=&pf|TDOiY9&3T4SB4%_=%3At3J)1oh@__&>$a0wSH`5i01K6O?I2aw1BDOmnT`tL@?s<ol0yH~774tN*kT4&Q69w*@'
        '`={4W+hvcq<xl*8?o)Y8DW6gJ<T3m!JhGOhC>(gMZ|=7bKYh1ME6R(V>y&&Rj{m|Pt@|7Zn&;Sh43}m_m)h1|4{sUX`k)gjF~&qg|3EBo)75LPlm*+EiuP)j'
        'v3ja84WM=$jZGdNT|U`;L*O=|jiA=7g|c9eF*l0I&ksMjua0#zoCh@<e@5Mwt3sJxb>N9Grwn5&KmL+N2g6RAgIOg)!&Zlej;R=c(gD=9NV+-pA|EDKXj!iY'
        '<UUND5Yej;DIB`m+6<!aNlPm9R8mS?n~|)&1EHnW3axE*U@)sAKMJ5?mw&?N=k3Gx@%}$={`dM@j*WNvd;8xvKfZnSxP5x_`u^v~$J|AxL((t5`0aNElQrJ'
    ),
    'instances/I002/002_large_02.json': (
        'c-rlnPj4K_4aM&P@*M=75<p`Vi)67X=N$3@a#$d61SKo%D)8FI?gUt1vEMyE_DJ#cXlJI!JqHJ||45_m>MGXbBl%dZUw;3)o15Fe-u~&v?xv4_etfrmxZiT2'
        'ypi3dhj$;pf0!=#?!xx_$L+)Zh?gIq?|<ZnzvZVJuIa&_yNhq+^|!m3|MK@gls|r&{rTI?%`Yz>81v)f!#jp-m`JpU^lGEUh*Dmbn1((5@bKMaba}b>>)naz'
        '821G~z5DR??mR5(ECJLKp}mLmwbe43eT8N9(;`K@Ye)-?E<V1Zvij+2y@gbh-dn3umw__RHUG+7^E~^le9Aj}sLfX2Utde@qexR9Hj2vKY}jiH_BV87Qlbx<'
        'm|Kh9C7SnRlU89&RMqNL+YrBO746=8AFYhhs(Tz;riDc-Vo+8}YZtCkoCO>&)hKQiE03+i7K)Yd9<4LD+1^4gAK%_B_02*UH|udMCF*Fdp@1V|qh5&xCaS|r'
        'Kx`0c$9ce#73id5MeA|FGDMK7F+tDWvy%C7n1)5TnhRJpS?ire^xLfF-!c?8Yhe_2P{GAz46kFv6*w?av)eFmieLrII%>TzwiF92Fbglb);|jacXK9kuf@QV'
        '1iTuOXMjAvj<(`dc&t>G8Mc51|MkwiWZ%|HN>MVsspZNQ7UKoGQW`2%yEdHbc)3&Xj=G0JjQ@J%zain5v7lF18Qn(^N~h9LDZ@;0X8Oq6g+;Gua+)lyY^fa0'
        'Izmnwg<@dd2fJ#k!)XzWoAo$0gh<bFgnSph5(g-y)Hsr85FTdbco7F$>Y;QU)d|-N*BR1dkVc|OA4ja8>=E|YX-_JD)ooq2TgblE<XZ^iW*v?bg~D2D5=HsY'
        '68m*%P_d`0wFZA1nejvp?Zi%|Kqb!B*P=yHdpc;Z#lAD-yBdm{(=aZmL{+4Vwk+RHO;}Nh^s=T1XB86>oFT0(s)0+qL)~{Y9M!+Et9FzG1qFw9AU<(3v|fao'
        'iA5jeY62a(aNIXqdi18);iTEnOQ{yP6`CS4l&Ow#ts7a%N@=1NqxkAFv<St`S{O-RBO9;M1vMq(Dr#6N(z=m0Q&|xacGULDCW#&=!_t(=g;j`_J~K^aEq0)C'
        'oCMZuHvgg{RI|FTEJKUfw~l;EVO))(($*n{E195BUHg?9B9uS*vy#(-Hb9QIjg*O=YO9r&ef{ddSroCG(;<5`@}1${)qp&S<D#<>_nvjAX1!~@%V(6K{I*-{'
        '_UEVj@*8gk5{}T0gR<;sN15I2-;)aGDWGArMSFywWO<`qLNJl9yvbhG&j)Mspormalwpx0hpN*?3mbKGy-p_$wpVa>I6wsxW(gDUoZpo)Qh#Q<*$w{8Z>kj2'
        'PTL@ZIzHMdD=cS->SbgDAZ3QbbV?fRwxe=n@5p6Z#*BJRf7}$TtnWWaORrFkEhs&Bck|aLsXsq0I7Z#s*rsD2w^Ro*%W{)OZX^!PZpkpE_WA8hMXeH80`Hwk'
        '4sL@XY)kQrnD>4%)_2>+jwpzvj_-=?m#SSi7Q=|ea3iW`X>5`K(lDfxt`Tx#cZXX=3X#b@4+a~}+*xzrh}Kk?tVq}#T0>Q3Nh{!kOx5ZK*pbe$xb<W$j%tVY'
        'INCPFZ9ygz5Ps>|!?fj2c4O`|m4Kc#OVfE>p@HHngvOEe(7ov!rF>PH4%`lQKw&e&2Zo><;!}h5n}Fr`QK&6|q9aK?d;6EGAwrPoj(e;+)pCBj=E<#)*lEd{'
        'mRE4$Q?52fStiS<ah^|wAd@_EEVu_Z9qf;c!c>@CGnS(t7+kCIpEcPQ<y{UfB09@xLvs;AC@z)k)2@geyo2vBFJGX%Vy%sV3(`Yyx{kStq$4UuBHKZw>LF?('
        'PF;b4;mU3_&iPOVA_OK_PB{9Z4<TC&Cm<T+kv0zbmT9dLHR#&rbsjSl;b?zkNTk%k+4ZaoEje0Apqj1IJjizV3@U|Z9t$BNUqyh^Kqdexxv{2)&#O5`l~l(T'
        'V11(CeRKcx{%O1HWw`tgzsUPiUT4Zz6ux*2{~um$%Tg5f6xcWS+lL>&Tb3)zo53Hdh)c<A7qR9SM(hoe7G+pb_(4hNkDJ-q=4W76ayC+{rY_FeSN=i^+K0B6'
        '-VGgqJdxSE`gJU`H&b&^QASxXrLNxnn4FUp!YLshE1{&|AQtk~nNl7RyS^4oNy<3dtEGgu*<00hU~Zm$Phmu!;CnizSnc~frUgu7DH2gdS9_=Dc`QoS=7;N_'
        ';~k|18fFvQ;g4Q3`{gMF-f#3uwW5-}t~6Fsd*-n;9SHKd>sr^ad#tK7YiLfd#nuN74yJX2K5=mh{b~EKeZ2q2hkw8Sma*}igm3@(;fIg!9=A^)-rxW9_?Wl6'
        'fh|(<*Z%-q<3Gg'
    ),
    'instances/I003/003_large_03.json': (
        'c-rlnPj4K@5ykHT@*N1C5`Zgocm3<mIfr}z9}ENv!Ni2kK$ZlX1`HVf?)lX$8SSn#%URDHWLOkLE@!5@t6x>Udey^U{`{w_tLv|>|8}J})5pKxzj?g7edI!U'
        'Rri<f-n{?rZn|Lm3y<I3Ki(Za@%-!4{rCLx&-`@7H97gZx%ft2f4!giAOHGG`Rj+-pMG3j{qp>QXMVW9d&48U@~TDc#oW8~F|;+mIe6^h`@3%^qs#NfUvJJ#'
        '$8(?Y=>3P+H!s7o&JsW^p<b=FVctd^rG0^A_2^pNbyO{7^wG3^0cG{*HeA(%?AHXhEd%A4YW|y4^ECT){Xjbhs2#0-<Wh|qt(I`9s!ihN=(&$gINZ_ftR-h^'
        '#VX8Z&3m_*X<Hkuc2R3XAiv@lEJKo4BNWw3>CwxG=$~9B*`PAJoAXGt2zGnnLZy0#pnXKKro-o8Qtv8eQQ1ym$l->bKfb<M?w^H7?$$%;EMmn8hSs%r*(MO8'
        'Cv2s)9^h8Ttb+pc*{Zb~1A3{KSzmO-5U5G<vEb}E>vI+MXH_a3HmtAm&*BhV8G%cIT!$kuB#dg^hZ%_4CLz#TweTU*67V(~SFWYIit~?p-P>x%EK1qk3pu-4'
        '?Co9%zKwv~okw!Xb|(Ii(Y%QC(54H*;Qt;vuG-h_vT77SSxFMAlCasa4F|OlAC0WDTBJyu4+JSTy1GNS9v1;Oxo3E*VgdX*biNdc@DyA0$`~ziAyKmq846Hz'
        '3IoQTB^)QFv8J1`@zAxEXc3I7QPkX0hf$SEG-8`FB$djT46LG!reKzX!c0dm;tg7texc|ojWwWlbaITCCmd^qLT*lnqJ&Ca>6t~5w=(b+Vz^riVl^t4l^9vR'
        's#e{m1}U7zw<g%-XDJ|}I0W5InhjrFgcc?1?tHdx6?*3*Zz~kfg1CU+jOfbI6auPGtf@Y7N%diALB>%!YXeO(s%;Q^d&1Wg=O{lfo#>t|YbbB{67?oV=>_cz'
        '-9v`L&Vu<B1ZSxe!HS9~nz1$ttBuPx)RYj_Q3~k^PHyv(7p@?o>2Z;jx;mQ{BDq@$Wp1(diYCNnLle@SZxaecwkZr6AUA5Avp(DLL4F!)GP>!d0&W7n4AV+a'
        ';`2%bU{d%FhjvD^wpJo6i@@C$A-Dj@wK!I`13t(e`ZjuqzDX&nPPY-jE)?sbvmAq8kWgZy8coAd{QjogS(dcB^I5xD^t}*#8^O3ckK>|qpKKmWHu<4UV85Xn'
        '<&XVZ*FQhpmQTDE$b_h+Q+w#^2yE|te2BIQ)CTi;#$ji}?LgzD!_2cR)3{r&exNa?ktTtT%CrP*SZ(H9bx*Iuf&ooD#Y#U~gwpTL5g4?D9XO9xA%!b?Ed&XY'
        '0z(dmrh^bbin__3GUiN}Vy{ZLKq2WjB;=6^bfpk7&2!V@u16pgBl3Cyq@umULx(q|a5<`>en+K!wvW$Ie|}hSh?+)3C=RM5lG7U>7KX_RwrI5W$i6r^PEBWs'
        'YvmCkv05IqoZL>?ocr_iCVM!W>62XT%v6VgIgYV%m~B(^NAF0m<YKbE$H{FgLkD^Xdc^M2!E_4ID6@nFf*f^u)|?zryK6`HGccMQog7RJWY9b$3u&c5w~xSq'
        '1bUDNAW%u!<J*K#$*hOK93AlCd~@lU!=9W(Q@|49YR5+#({1`%bZe%7hPn7DoTAyACXEgd>!-s#=&|UH%+rO^Ui2S33RYzl9GF`_-ZO<1oz7yyWF<}jqlOac'
        'YTW|=O0-kB$=FIAPKK@C<V9;Lh!CH6n*7F>r`soBkx~WMLWsSedZ^|(H7QJ>LF=ubxS#xmR7hTd5itA!o`t$SC!r|G2(qu2jIq-U0!_%U3n7i0{1b>}ZyFQd'
        '9v^Z~?r_MVm7F2Xto3Ec@L$c2%6l^O$N5JfOG(=47%L}$QDmVk!k#*Y8&C1h{4`)jCP5_;3p|Ks5n=+O-yfkI%vfJhRoJ@)bSQ*|-0zB=8k~8atPvz(7QGVy'
        'RjBFKtiu<?`7@J#vf6!p`|$SRaoKC|`a6Dy_qn{utY1+0>@oZ!yw$EtQ8<uaU*A67{qXHFt|+etU)j<1RH;5z{vkpN#xcDsf*dKszVa_m;O*f^;(U)`5T@u#'
        '`|{+LVu8FCYo3Sen?>2~Y5y_3dWn+iHddLNzM({$PqL-1+<Gh8vZu+TpFDeB>l)22g~EldrJ1rVvlaDFJhF~Yf6*bs)*6cv$rJZLi^Y&4zS=PeGmxY&*HuaL'
        '6g6h45gaYtM79k{!ae)kFmw~DMa);{_^60~TIIt38mp&6aw9bnXzr%EK4lz@NN+RR=oho+kB@hc_qYFk_tV>Ncs8E+_xeBYzJLGb{_)}6+uI-S@AFn>WkE*%'
        '`akSIK8^'
    ),
    'instances/I004/004_medium_01.json': (
        'c-q}p$!;4*5WNTRKM*`6043Dk)j8+j56Hnlpb$(<*feBGu*ZM_!~gErL&@TVAvMg<h~W#_(_3|IuU>t6_S0-O|9$@JOc(v|xAk?mT6UPAOWsbcuJ2y2`U&4o'
        'bg$RlYIn!O=l%K}KK^K<+1I&#)CO1EEzke_nSOcPcK<h<eR>#R&%5>N8e1;tQklFur8p-Btc#s(o42c1y>xn*{Jc1F9rk_G)7!z-;%UXEy#!_<Bad*mDxB&@'
        '_Cshk^|Vw`FA_#YR4ja)Uc=~o)1veK`Z+&F>W<<A@k7U`S=3UJQi&<bVz6=l4ZAuWzLtfZ#HF%FY8klu@!BSzts2ZACJ=9h{4_y0T2qsmm=iw-<+!;<NMtpL'
        'vK=W8!>h#!b{nVQbp0SioVb!`rk%$*!~vTzyQ)<MV#z_Psd;#<St%(@a;n)zx$CI6&ZpmT^`4Rgs5dQ0T-I7}1=kVI`D(KvK+WZptc4Y=AfO7QbD++YbH#-i'
        'X_0~}t5)?qbS)smm4iz)h4ylq7{$SiC{zG>UJfFT)pRbJ5~P8UnHqcJ)Vr9hUt<8qL{ca;O40LpM}Pz<ol!Y}BpHVhHPR#sn=k^@b*kM)`Rn4i!_KAOarK_g'
        'S$0Xh&~Q!)NZNnM+4i@UH2=6+(!VgnKGuj#p%DThs_euX)+pF53vp>R1U&Ka8C(CEXmPA(Ll-$fX8NtQnS+Y;Hgg$Xgwn1>-31_FyaQ1EVnQ~s6*UYOr0i3R'
        'kDC#^qNysvwXac#4$57dwpC|IQ3MB&-`IDT+dD`aB?M81Qwj*89*xmnX)q=>b)+e{WUvhdGNaNWl){j{=7Y-I3k>)rtp+TDQdHwqQ10CuC@X|C2YIVtv+)lh'
        'j07O0L+=6?-CIZ10PO?yLZT$1@~GDB)c~vtpP7Sgz@I~%@tE||vIlGgh_mMdJcFa)BtWTp9*OA}%gxQE8`tmf|4N>}mnMLJ5Iw%N74{M4#j;zydo?cB=(5(v'
        ')Ic2pdWu3bu_FaOSMVsLFsLYKx=p<goj^?_AW9^X-)o-JukE!_fS_q888oqf-kQ<^O+}!EiD^*-cL=E}fmc~8M`u+WW^DkAnu!hwcFoCtLg`1z0uB;71aujb'
        'O<7B}a?*bC<Rp0Ct-AH{uiFndFR?f7(`f$p?c2NSb+@^_S-xMd+mZ)SYlS|40i6<7WB'
    ),
    'instances/I005/005_medium_02.json': (
        'c-q}qU29uM5Pc8iKL|awAe)`<nLhWSKcEkR;tI7DiHc*JM1?@efA3k@PIT=^xz1H+i7~pX-MPDS=Htw)-amgfo6Ucn|1^`uZus;1a=Th?G11QHc4~Eb^J=x5'
        'u-l34tMzuZFLD3%Zv6&de(R&z$GP384=!#+e);`}_Twk9yT@$y{(b<NH|y0UM9$i|Fhv<hi7S!o{hm9q&Fj_6-RbRq^26fDc98p~Z{H3s7GDN7O%s@<QE@d6'
        'O<~ofiths1)VJB0NYYIrxiz+NxQ5aBcaP4y?dS9<QulxljvqLNT1Yh<--4k+$YLP)SciQ~2e!qoN#>McWvxi%^Sk!Auqx;B=xGCSf6_6{GL_3LRl`O2@G)A!'
        '6>3Cj>AZK${qSNj)@)<(O@*h;xH1IU5-cTg0^f9F1gS+cp`fbNgGMXCe}TqeVE3wtMjPj?<IXx2yyNIboTABDV6v8xo@`_C=A+Su^fc!u=d3j~0Msy#JW0-W'
        'NCq4clrX*Ed1zOJqZ{}liaA>&ep=3I6KkoN<%Xdhau5Y~U2vLst1Oumeq-^SO$6B8!^L6X(#8tinNLEgEGQ4zioL6aLVCz-U<yQ}FnW*B;HgwM(qCuC9d;^w'
        'XU74K@eWXM2s1f+<K|zHxczZ^*8JUO**?=8_9zl?LjVnNQ%24%_7-8#=phEE-ZWykhC-oeAghs~J2=qH^hj-@3JSv;9Tx5N4}G<}Bg`Bc_+G=cTdK|>Y%Jj_'
        'O&&KE?=~a4imn1!9p%u&IZ2iG!=o>A-#$885|%-SvqJzo!4;7OHqM5G%cD`+bw`l3zHy^Wa~U2;y=nxCCe9LQWy59EpB|dfweYDPPbKA@(ncT#N>Oqcen7yx'
        '_0AiLcy@J#nOi&%Ku)n}_TYeo@s}VYP<o37#nC_m_rn8W;_AuJMI6EA57z}n7oS4tSR&;}K)+aSt~T3o_Z|9Ao9F+_C4jyY9N*dsk2&VWa=Uu-a$Kyn^THqQ'
        '*4FPSf^swsDz+eSfIFc|r}3Z=e9eBKYE=UtTSMA=p3JLfciMtLQS_|0ov^_qZM!K87tZkN{4*7L@6%ED4Q)3GdQv?tcCalt8$~-DoT?Lli9ng`H;fXr5wNKG'
        'bW^6|79m+Cjh>tYZ?~)MdilroKUaT2*6-42{^#}Uo6GffbA7dZyI%Jtb5uQh{_MlQns`_='
    ),
    'instances/I006/006_medium_03.json': (
        'c-q}q+iF`!6nzimAB3J-kj%c!>`R~f&=2TCptwS9MWW)^CQ%^}^6y=9WXC#kBpu}_w8S=OJTqrs*Is)ceSG<1GMWB5{b{1JZu#@-X0u#uut8V6-CEw<zgc!0'
        'b-S^7v)U|oZ#@3{aDI<}erv1A=e=&#7T4P=zx@6K{rGh4;bSuS__)BGcdO+MuFUC5RbAc4f|a=VZ0FYc?ecY}oE|qn&5lUJy>I&Tc5yvB?bkR<5EWwaLfxO2'
        'QiSVw;n~=yl_{cd6_?^Q$}qS3*!;U;^FjKQpK!Y4cTfAS{#uKKhbn2Ba?X0!o?Ec%&;g;X1SrjkwS;SmN<Ac2(zRw$PnBZoa)urhw3;O%S6!h9+775;!@a6N'
        'U|6Q{u9nB;^=xR+2KzT3?H~!m$4a3RRmkKr>7fvc%0;q}IpT3htQHonMY$v}V&mdAG+*=M3A>no^WzSl&W?h_EJ5?g53*crKz2Tdtxr%>Ij3x4xri~G3oEIB'
        'R`>;w(OOrqQCLH*MX7qYplU|eOyXLZ&jYm~C#9f%l2H(LNC`wcA$wlQgSo1Wgx@gl<|EycT51RrQA-h*izJ3Q8x2$iqR}V(FyVO71Tt!*7s2nym<>zT{6w}c'
        '<=}Du1~3Dh33vn>wdwP(sMz+gRW<#vUeFiDLOf4o*$@C6)B-Bnp`ea-yfuR?0*C=?wRZ@jC-4_Kvak?BabT9|1Sy+nXh{;+JuQe8hbWlI!*Mlxr_9EQCq057'
        '!Q=UC@nJn+u;{uRIMy->3aqBnF0XfnaKMPhS7a*Wynn6{Ztf1YE&y3Miqy{dKwJwV)uzc_`)%S7+R*fh;zg(FVYX9e2ur54Heqd0KbMp{Awp;wfl{}MW(LUi'
        'jX+0<1WUtIW2V%-V@wc|>;>jI2I4sBGAghVfR8XT099xE5h=iuI7dY%t1A0WM<GF%D~$o!pIY4)aQ$krzFlvIz3}jVIzInjUIX|$@#9-Z;W@{=T5Oi@UJt_>'
        'T_t`3MT3bAwa|NA`3hH26akKIL#9P5VjC&1q@anRjbXag)8-A&>U?XhgLY~gW7G=!xNjC(D6`Qm0$`dW-|j(&@VT*58i=u8*mVTfBH?)iI;X|RFArcX#I^og'
        'L78Ah868UGTtu_M$<8i<_nYNrwfN)ipWDB1*B;7f`sdx-`<vBfeRsQfzgo4UYHhT5`Qp>R>a17S'
    ),
    'instances/I007/007_medium_04.json': (
        'c-q}q%WfM-5WEM-KM*`604el)dVJ0yAK-%lLm`-iuxZGWV6OoKhX36)OFc*`q?TD439QQw=ha=+H9bB0^7BuV$@Jy)#YAU)^S9Miw_J4SpbOq~Ew66hF8dDO'
        'baZc5-Ew=z{m;AcTl{$4T9b#qzSSC+n<>Bl@eBR>IPLB;nS8l#V9tlt@(NStbfHu-ta_MxjfmOSto8flo8CCxcYd86*$wl)>*`J8a`rr~ah`w`q8c1dAw^h<'
        'yZ#W!#;#U&b*A*1B#}7`)~+_+HErJQKIKQ9ZsFdszHL9%h-=hZwIU{UwlnRi2it%SY>Hq@(Q4sIu4>|9hqhI%RVdjZiwsde!48(QSzE{gS%sI719sS|3XGAu'
        'nq}Fta^Jk14JB<bzWHc?oR(3rK~Y#MHO~_ss>O|KHMJs@G7q|6JU|#r<1f7ODB=bOY<@IiX9IW~-ykz2wU}#BuH-%>JP)+(W~iy0c5aC^OoITgkpy1PAPu@O'
        'k0eEk7LUrXap*uLv0DUb;XY2M$=amWG_1_F`tY$uYAj@lTNJS@)key17`pjrcv#H{4#ZVhB+e3<AS;njH5Dsx?$D+jU{?vuBHcjTK9aLxv6>$b)|ueVpTYOM'
        '89`hecoNyPC^GWDII-=sF*W_XUeG_(g?+ihnYbjhKtss|#o&V}j7pUXs*utNX(#LMV6*}f^&^(Ho8~|*(~L+K)DJ0QL{1rx8K~!~-8}3?Otm#^chu6vm`inL'
        '65^-D#pm^a%A)NBUW+3Qp~4dsdb7RJ7Bwapx6&it8wX;piTs(M1r_sAo%Rbb5yeUxJ|Z=@McIZ8;(%re@~A+!?+=TLR^S)p0)?heP0GCw1s;1f)NTdm++-gV'
        '$|>RM2}e-{u<kp7M1(VgngFyVRQ)V!_Jo{V*m3JrlpcGi!GCiIS`$vi<y7`31a3KVYkY$qIil=Wi}m%o8}{bm|FnYszq|za2f^{ZS$LXdUM;%ihd0BtMi;gH'
        '_30#V0c08bEG4|vk+K4Liy|wRaoiD3wICVxbs=0Va?ZHITh!0mj<_cyhuA1@8<pAo6|%78v0V0703JC=G>mHce9$+yL?ML7HIVrwtB(B7O7j+v1MZ*RMNP+3'
        'sS%Ewzr@LB;A6M!R*OGxK3)Hfxp8-jrhnbMzr9*@>znJv$JMG0c|Zhs4t@OwR?Ao6'
    ),
    'instances/I008/008_small_01.json': (
        'c-qZW%Sr=L4BZR<!!Rp_X~|9QBiFSHKfr|`br^N9BYn|cp-}vHGo3!B*0xvb!cu4^Npnt4l383{BuRRo-XxeU&D(Miiadw|x~g#%gGs+wI!xmT{W28ojP>Ix'
        'K9PsV+Da1Dh1%#ffxD+GxZVa=KS{D!8<I0Ei-Dwcpi5x1^Mo3#C5_Hzt+Z-bye%<d?flG+l#{#@|89(4cADDhTF03XSx1Tp2#~zBHjde@j_<XOtMaMZYTBZ{'
        '1HYrJc8&nFHIBUVY}yQd<k0TvKv`J^?bte_G#g{^a8Z^NM2BF!Qfz$-WNr4c*lr?WJI8S&nzKagG&4DEkSId2O*5?lHc08b%HfAQs99<N15C`wp5?m%l9<d)'
        'SO^U?2+DZ3zZ&x@VlQeOK(v~bEP>pa;3%DaOCa<pXQ#X)$#s0BpNG5}RUz)O)tTq>Uk+KtGHFfcArHm$Elwxs`sQQn7ljPrJk@02teo`*6d6*U@y~SZ?3I^O'
        '!L#W8uJwJPXQ2pX{yhE|y-KcGjVgT^4<~~%RO3-TE6Zib3UyiS&o3JrL7M'
    ),
    'instances/I009/009_small_02.json': (
        'c-qZW!A{&j480@q4^d976jrupJoa$r&=2SV32mdaM38FPT|p`#A^sg_lkFx@b_Xqo<`T#DJilj;^K^QWW%>8~JfmV`Uet@WDqC~F40~6#Sl?C~2ltNlwr;C&'
        '#`bfFukGWiv$70l&>8bS@a@MJ___-YuPl4o8kTckR|`uygBgj6I7S6z?;`f-Lt1lJ-E3;Y*7;oQfwQ~=r+Z^w9Hw>{Yd;e*DHw%OoPx<qBQ|a0@2-sldXBr6'
        'j+jrXPuPnGimDVihzk&lN#0uuV@2<v+PHuTIK%)Ngb2~`d$<^h*>b@ssG`!S(AJz6se;l=pB<>3B2qnvz^rU%h14hX?yscLB>P(VV^hLE_QB4Ra}t2aQE-m^'
        'u1==`Gy=zf>OHAM|MrSJHVOB`pj^PH5CQ}MA(Y}()X+tl+1Ain>-R{xESqK1rY$!fxk3NSE@LW_(PS>mwz|Jb>l4gk{{*`Sj2`3&vfb?kAn`s%AdQF;G=|S?'
        '<rJQ6$K<Fvzf%A4KjlMPwRQP(^=El)xjc+3|FybXFY2~gEz5_x-h}M_Lp(isegQJpLkj'
    ),
    'instances/I010/010_small_03.json': (
        'c-qZW!EW0y480HNKNvoBfD@1uDN#M|un*XwK#>{VYP2rWBxp6DK+%6M6DO;(tg(yiFkeiO^y7OJ>F2XgMNxh$FAAzQ=9hM!nmU;Srr5ih`RcaWIHY%^+cq_M'
        '#_qU{uk3KOwu%C$ur_9W;OqBu`1}^!zKY^`XIRcd+srLx0#k<wP9Y)zi;tnovby``W>XS&&X?*4n&l0A-5axNnAtGaaVDe$q~M%#P-OJunC-XmZr#Q$e2H%@'
        '&8Y8{&k0~e=Nt(TXb=IZ_VNxX<dWV;HQ1mLNZ2t0`1eqeIWlkv;6RxjWo35etoneQQH3W1m4^k2h!+>V5{i=75ncN&C%ePGQu)-?@Rv=n?@66NgeWY*Qzpk^'
        'g1{gEL4rNeAI`>8H)1dh$+5)XFnC)r@xYmyb*qTg3$hRgA7TW5M9O8|ExI&rt?|U=`Crx;$1=&T=CV%B!_Bxp!8F>VQEjljt?8+MKd{mF>M7dj5Zki+vp!A^'
        '(NE+0hj9IHpC40`+WN=x*W%i8WqVWQ&*lAU-llH3s2|&Q6Y>CPNH4G0@IcD'
    ),
    'solutions/I001/001_001_large_01.json': (
        'c-rlp%a2{zRmSI$@;{Vni0sOKKLQLQ#|c5{cFSop!O_)yoa?^HbycYzO`E6(fFcnI5E4@cga|P~LW~jOpP`fd8T`Ie@2XXH9mQ57(r&A(Ty^d_d#}Crx4yN$'
        'wa-t#{<WQ*-Q$z_$?5U#H+Oc|!~A%&*bcMp!E(Nx9Up8@Pc{epyN|}}4i-NimM5D}huNp|?diY=+@5ox_?n}OxqDYqi1qB^#c+HwTO6G3uefgibh|zK@yq$)'
        'jejo>_D_xuw*2f*_3xdFFFU&TqqlwU_uSdHKYDcM)15!gwOV{ECDroi0XM$)X4kLkz2(rDad+I>=bOJurKONs&ln{c_tuxQ2kag%hyD4{<^XFS9}mY@HW<ws'
        'OGwqFnq7;nl#9olnLP7g=UptW<=Aihs@B{?E6ko*Uwhio=J+SGlTVI@<4+E@tINeR?sRtP@Y!-WzB#Bzx4#Q}vA0l5iLLg?`sd-X%hw+I<cIU;myaqv_f~w$'
        'F*g2ncEt~#{lL!-F~s)dHCLv+9DIs3q|zIXRk`8$m2%VTR=QlCpI&^Up%3$G&UE(Y#y>`<d35t9?qNT<{(~Pqdcza$e%inHCp_?(@AL`gGjBZM>L1r1w!3*X'
        'fBBYGa$mwK{jNUY+A3Xq`}w1Hw!0o{_t&0t0%^cYAfv{+BXY@?Qhe{J`QT!+E&)6M#Fhy;F7+u^dfNcZ&Ej2iDRg0EOz9fZU)>h)1M53r9eph|#s?4T@dM`k'
        '`0ax*2kyKNHHL`A^ax+Vv|-(}v$dXg=51YcXB6)fEn;ZBy3!d@@E0`X=72(|84oC-S6@SG$uf6h_O0V8G3HEwH?GMcm(m*3PdO3sCmHu4gK*IWELIEu>qVj2'
        'aL!hooF><lxjtJ1g*qgDml6w>Yn|u@Z!^UM2hnovi93YQeQo9?p+uIhLS1qa6PYy3+pF;qJ3L?v*1D(KAy(ML!A*RAZy-7{Nw$tJDK}U7YHqJySfCQ&x1quM'
        's)-&kr_>$0)#t>}jWzVy*It=i#RPRCuKFy#>3x%RJ7{osk82RMc@Ms2n4$q!)dh^omViC8lop`jTgAD~YL_71J!z0ESZ+)WP>Zae9iSSkj;RW$6>@rXcSU-D'
        ';5MJ(u<QoIkfmYk!q#QcrtUS@BP+x(V)ZfI@xHv*QVV1rEhvuR%VOHrf<vvV)Bl(;zLAZIRAok$wQz#(cL%{Nkz64X&IoPQTE|uye*_bJYK@p?E(PHy#>8!U'
        '4v{a$Mfel0mvFs=NAx_&9k_AnmA?Q6OKpsk9K?45R!pAo=0h^3(#ZfdS66)lI?UY{aC$ahAM;~OGc61g&w?zPJziJLjnkSV*^8khoW@z^WM_jAxJ(2fQ?;NE'
        ';H<b;1W!PmSn{M{R<<>tRuYI&gE#Ha6#rc&2*d=iS%dI7cZg2!S;5b^f;$k20w@h2`ubkcH<1l9-~xf^u3N+}3x!;++Vq(KXoZx_oC2`ga5QHzT3=%Ux<ePJ'
        'gq|nTw5(^BES827CW9M_sj=$aLw~b3A~<#@cPH8q8_Buvz;oV9fz2j2@1R<a7a9ITcUuU)*GS;3kO=mY8Om64kU7bZp>NGwpp~0|H;QmtTb7RjzFl6#<LWe0'
        '29%Vfk_ix8h_}{W(=G|@w#0@bmY76_0GIG`@we(jaTfZr(UNcM6^N0G?+$%QA;8{{;01wLY)k<#15j~Ek9RAWSWDqLA*eI{AYgNrV-wE_L!fRT;$yT)!8pm6'
        ';OB(emSQaiwPh`;ieDb^ZTOy@TjVCMB}TC9(L^0!Nhl6>1~I^CF5v)x2&(}TBgoe5GzfwWd4k!xPPXJNTVW<}jd^DnhH3KzM*|l#Ngh<COo|d-yB1?*mW&ZZ'
        'GpAw0KvzkSz}I@0yNsR-qQZ?u9N4PnFvTGWXuuR?t-o*fdp=fTu!+A-sq=`c?8w@z^~b{tfs>hoYgouYKbD0p%|ogufdQ+hp++Q}5szXN#f`2QyIuR7ClK>k'
        'CKLNaB1GcFADOp>(SF<y0w`QMwmNCU1*K@ZLji(eD%G+k3kq9gEc(tcI1^z*kh%s23QacfS9`K4Ao(#UrD<6)A(Yv}URAudlQ>*m&>M&-EUHNn6lVZ9r=6hS'
        'ZNV>l4f+d<_C&LH2){`%!RYwwlHm)Aw2&q817OAD*47^5#|b+S(;GRRtJYS<wlVdJ-?;(+`zg-A7+}_HbW%odtYQmF7NN&uu_;w6%Yitvqlgo!;MCS6yl6WQ'
        'i0ogY>9nF4BWMb?8Bf!;u*LxM?(kF+EwaL#EZFs;=ROn7a7bq{&Wsi1D@~h2iRGkWigsZKpdS>-W+p=zCcuq1=Yr}iuTD%fsDMV^OE|O2L8Kp`L{aV;;W%$6'
        'zW2yjU+E-Y=_Ft2B>%^Ck_;^uu~CUQHZx)CszSnxT~|JDg>zsLe9kI-fqi{ivFt5FxJN08Ug~ZoI5-f^%Ad&XNc|;slvva(FpZACW!jG)Fp7J$5?2e{Dl0D`'
        'Fi(tDcWiB^3Ad(h)0<o4c&};+Oo_ywKLx8LQ|1tBC2gsNsWsxHS#IRBo?k(0;6D&FE6zf*VKf1PS4k=JM7`tzqu>D&8L%$&5&mFFbwq0ja7apU)SnUTDsWMQ'
        'LXdP7$t@<P18=s)0|(K93J@wb-~&G1Q&?&u7MaWw&d{gnCAXL3A%=LsAWXreGvjgjSeG2$Z^~FwU=NYR<?PMX^_e6^MLWls>s@F&!w^7^JVv>&1UOSLiK>Z_'
        'ZmSQ7bZnYn;$_sVz3xIN!7SRTG}4tMgl5*BA)mRA$u0SY>F&yqGp<&kmr0Xt(@Nx{O4(A8gH&hN=_PhB&@6|AWm}So0Ixb#znhs$C_8RV#WxI+CrTz2Gqv3F'
        'n9SAN4%qja<DSxlS=8>ry^0AOyharQ5=lj`refmcTp=mX@9z$ViyP5b>&bMIwboubY^a17O~Zr(r_QP|ttHWKAzHHpKMSTNbyNx*CwYTcY{P9UDQS|FU=&hf'
        ';`Uu$sY<ieydh0&^mvjSzPAKcPj*_^5<Mzw>t$LEVXU1sa>rV=eN4fm5G7Qx0R{@YCt2mPp0yy2`zdiWi)B%I3Ui2okdr3rCE$x>CtOltzMFbU>Lh*Yz$gv~'
        'FiRaSwIY=)rZ#q0Se1e##{upWK%C0^E!idZd1=}y$@OFsK!T10j|@TwGxp&dMLL6IB2U;bB@-v<JF3O8b#P;%X2RzLzXFB;%v<Q|;cMjUbp%dpB27(-RXqpb'
        'Ml$6r?n1f_W)RQ$ME4U#ld-VL9aud!m9<%5xR8j{!7Naa37Mh^z#@=o>ejJD6A5Z<4CQfJ;hA9t(566jD!3A?T9J$6US}<1^}#5?o@pjyy$q8|+VjQKOjO@)'
        'lHhBI^&J-Nu$$+W>|tpqmShqo(+F2{H_<}DnAlYV;1gvIQ!r7SRG)OLQtGA&CIBzU1|SjYvlT{D15tpAqK7nR>pH%+IJQqjb-09XhC<?KV<H4ZDLb`I>}CV4'
        'dQkyX59sE$h+@exmMB_+0|m=kHA`59fD)>l$>oT~YMqM>tSL24luY<2DG!mbXdjzhcc6=_!mL)HV7{5MIlDRtSF3JmwkfDHioM4Mthm_w<-cl#YHGx;CfO3{'
        '?_;L|D+@0-IlY?Fpq)euurFKa$7aRfvcv!=VscX@6U;72IEhhsqen#Aj|6S?3b64^U&b@Lmv9YG<EN%%5+Ed9TtxJcjWJC!@%Vp&i2#nZSQ;g6C-MpY1~`!^'
        '{nW0cq)RYPh7ydi)iK2sR6&-5OjJygL>oRY0?DWE>A)QOB4G)jj@d~gIEd<XAewsqvu2{+fKKcNisG$d{#NiS9Y#DXf^eYlJ(>yVpCGk>mswt5hCMoILh6UG'
        '8S+^}tGaq}B3W@|nr2cIb!w5^4J$EJ6CMjRGmNgqwi+cBqnkupf_lD3F7V2`fwn3IZE~F?HOX^HWhAep+>%Yi|0U27GSmZLkzbGj>cX784zWbD{WS{rN{H$Z'
        'o=Cuo`T&DEV5LO$kW3b+#^J7phKPfAQ!-DYE$XlV&!TY&_%Qb9NO_l0+E=p4SF*`hqQ?JI*@X1LsfoF%W!lt4h+&ZQ0t1cNQs<rOE1<VDYt>NvG|}YE1GrB#'
        'A^g__w-4&QFjLK<)({QJD?yp4QNMZ8j~_6G`y>-}I|P-e$v6nh6D5;dmbN96TNAe>lUw6>zmf@@lhEjtJXBjSX-$U^$VgOlskUGunx2x5sql@dW2t{dG6q>Y'
        '4%MgXC2t>ule9o45X7`q=(5Tz(7{HsnpuTrHrqJWX~^n{<u10V=V0Duh=+|q6*vea`Mc`SCczE*v{R){?Zc!=6V;NNYw-{}JY*2ova6$n<PB28P7Limt0g7J'
        '7Q0ecySI@<u=K17lsfEky$3$V1K_0dDlJ$ocBCLWxsfDgL4nIewIq6SRvj@?)6w1b^)t0Z4NE$9LAq!myDB3UX020ID!*FSI8t70t}ICU_XJ2gt2{^PC6et_'
        's!6uA-^SkHO!A$)f%cM17+q4QcD;LA?yUEU4|biomO9_2>Lt;|q|@m-*mYOek4+h+=zmnMl<(C`Tv1$U#WiK}%}jlxYR}Or!!7Udgh?-|F=eG5gxPE+=4vI^'
        'JaTDd{<d^Qrki~ros+6z3nm#W15$N7-`J=51J5U`k5R|nfd(u24=UEF7dxm-TJ09sL<D621@2=G()-$_c&jjoXHV2iq|S|JR3!D8$4jC=>u=Vg6R}OP1j^$>'
        'BO8;n8tzd`fJWGnS|#$t)_e(9UD<WeIa2$SO-e~bfr09fSvA!Xy>%eh6rmihm^A_-NRK*p8FaEWy=Sq6J=P=atlzck+4&MOaKNZF{MjWtP1cEKwt^NQ=Va@v'
        '(m>&LEyRfhCSX%-qE#n*uzvHVR5Bh$%RPh9<}|=kRoH<7wOHE)bg%XeU)4RK>a(A;*8)K^=?(?L0|__zPO7RI0;*Y!)Unu7iGD|P00hnRC6ZzZL+qA1mGY`y'
        '68)%95-GcRG!Fk9kG)|s`#4bqo<r4nT=n03TPFc1Fo#!Rq`XU=M8_w+T(LA~Nc{kP#-*Dgum=q8kxB^vI-v-i%Gz(mluC%!gwQZ5XuVH6TS5d6D(y@4v_Lhf'
        '5e1f2RO7m*4=YKSC{-oHnsPNE2kxY1Z&8y5!RZszvhkp(AN#;_Po}yz&V+bh^}ZDBkWHZkca)$n^y{tJLP^Y{B2!6C+cfZ1?*VWrabF2TvxO4&1FMxK{f2vV'
        '5<zNKt=qBwR<OmlU_K(zvg!L}z8F->J^q@z9d{Wm%!bYAN;HpEht8Ue<w;erbE&pYqR0n{(6(u5Vs->qBf1CeC!nL6I!O_~(z)eg%Oq*!4x~i@L$Aq{Npvi='
        '*BV?0p(hnRbc!JByfVvgo|x0A8_{<iIZ|3`5=DVF&xd1K`!#g0j+Urnm@s2E`BX{Q+dkTOIK|fK)y)Ou>kwHPbp%r*VFN{gKd6f>cI$LFPXbo-h5_ar-=#*P'
        '1eBa!birA6mM6yXv=kSr{BMdRzB4p+>WSam$7|J-s20nyhiIBY;<!DGS%P}8G$j1LJCRkDa%wP7&*$;2RZe^lcr+CfIcZS+MRI)UZK6U_rB7#3rf3NDX9r8N'
        '8`~K`2xm9mXpDGE1rtju_WMD=>sp11MJM4W3M7d!G@bU)0TPq=MI9@1V<PChT|-JysTT;M=B;i8F}#56NUwfSuVaqkp#sUZ_j|oM-JWcYPv%D_vrqVXaP<1h'
        'p)a9%cf3Ha0lOT;)w|@3x5(k^S6;3+#C<v(y&Uw)vXi6J;p#W9hU4S;OWk4j$+HiC`1JXApMLn{={I+tKmGo<KK|YhpYqMO|K!QX-+T7q&a?0Ad}rqm{&43z'
        '-+J=#^WS^=(GNa&@<+Q@ciNl`M{~XDPOlfM=Z3flGI!_U-!u<3{^}JKDXI?l+sxy`XU{*-$Ul1i?2n&5`S|I#cfR}lTi^cP(+@w^R6hFd$Irfh-yAM_WbU6s'
        'c;i~APy=(1<8i|;X$}|l#QWzEA2f$TnC@TF9P(RzDZOD1>TM;s3b@5tzARtrZ<|AY(0-6K@@35-ofDhSuVL4qw^&|Xk@Fcm?VfC24YTd$)#hY&JTS`DXoTV}'
        'gsxq^L~%a;G@QTGa(l3tZ)XRGe009uoV=bL9vyr-&TKv39uMblRXp9-tw+POM&?f@I402jytK2+fHtdfL|k-k=H0{j@$qdV?Y^3SHai-QH>=Z;@`k;j)B08A'
        'aH4ne!{f{P-r0K-XY>8l?EGb$vnij}8ysiD;pXMh{P2_6r<;TA#Q^=D_iEI1W1|c_HDCYS)yqPUFygDj)01IkzA^Nw>3R2be}hNKeyicr&G?+zYBPVie{g)V'
        'S<Vjjx3AA`F;=Wb$`z`jSiYR=^5AfEoDclt#~<WJJ0G;2r>EQDXh(D3?4KT-9`C$5SPk3X-x)qT+-{belkMxBqv3GAIT}_w>kUH~9$&nfb4Rn^+xhTd=W=M@'
        '7|r>3e6y);dVF#;-|V04Z1CoN=D4@3p?rS%cGL6U&t!w`Fir_axVFBVeQYy3{$w6<(a6Jm-IQ3wW$R_VOp7>=L-6bQa_*K&kIHJ*-CVlZ0wy}|C9QLx*SboJ'
        'mi_W#3+$c@pIyJLTcp17tGZaLvKixi$*xSxg|F)Y9;0?+?%UJ4@SHMV&(&c!EQi6z^$_CaZI2JO?AvR1PH|Yn(*1fB%VOw5tc!WB>-pTRmfUcuF4fgAU*IU>'
        'udD3VLrn7pb6LT2+U1>(SoGn~uHD&{wR3S9+#HKAeT=eNtV>ucY3a&3xbYGXTEwhF&1v28;8%TE&ewgl7%uO;WW}%Udj(*>`j5Z-&A<NgfBy5Azy7Dcc=6&l'
        '|NZyB`NiM-`tSbzi+}#B7cai}uYdUB=YRX_pa1o*{_)>ly!c3Y9+&*$U%vR+&(1#f;)Tnzb8B2U(B9$ecVd#8h`T#q%@0p*7=2i+b65{`RpMg3Ue-LYWT`HS'
        'U$mu8AYrLtv0k{a(u=>AdI8^D?<!bzZq}}r^Bk3C%TI>oPi{P7nYe#myP+)^-h$jBuKQwGsgV~BK6k9fkX&PKb?yc?Ps=<EP5B_{eyCTDcpso%UT_Og`O!X('
        'FyiUv&(Cn+;0OqtZ(j=thR=rO={X8rN5%E&b~}^XFG1fULdfjQr8JxCOZ|--`||A4y&oT6yy*DW#+6}aCJGPR`5`~OHmk6gTWeC9gzWvYxqtWN>CwSrGaI4j'
        '?3Ux3Y=3lpvtE1XtNG#KX8+}kv2E6y%Lk9p^7XIr_kRJEWQph'
    ),
    'solutions/I002/002_002_large_02.json': (
        'c-rlpO>bq{Rfgx0@*gaZt1A2ZBftQ4iU>q^N1Z4WD!Mwp_uT56+_EiSyXhwC0iZ}k0))hr0U<(6kPu^p_%n2ppTYAUf7{D#A5ldDbakujvd=wd@3q%@*So&X'
        'kH7x4y}kY2>2P|s+yCa?{(2mCn}hAR*d8s1?P7PdJv-eT9qvDyt~)yT;kZ2Ad@?RR8MbF5ABZnfaUoRKLX5TaI6imz{NjUgce*$@Iy+o(-Qn4Gd;a6s!||<u'
        'FOLpSPmZ?y?2q*Cy~{6qd+vpMW_|B(e}De%51u{o(|5jq;M4wr=h>gum-Acf@0R1?aI!f<fV<teyWUoMk$fn*HP;bStyhBD+k5U`v{*xqxwevh>h0!l(~I1_'
        '>piuUqI0q9cQ>ARvf2G;ar*Jexcm5MD_KAIr1MM1PnYBF#=@?*bp4%wQF)pxHPu)`X^nf78_#_2`@=`mlXCRM_mF$`wWpr0pY`1jzv~yr2xEKt8JAw(d(yR='
        'a=8-uk1xN`LdW5TMx6h-^^e=9a{p|;<R>?O@PlVx@`U@J_V4@&PkiQEeS-PSTTi(D$IXZBZ{7^AA2}uWYdEF<uTQvfN|)b${_Jg9mv=zDE6#f`A@_FYisxM7'
        'qU)}5MRTEsl*|3QxRyc%>0)XwmK@rX#q|8~HQZnK^r4Wsn7>`mskK_Im8Zsfd-MU!%q7e@yeI7Xu_f3Gcg;2S>V&c}#FS^r>Yk*H!??3+>$vVL;ay@y=%H4J'
        'A56}7m#Vek?0YOFq|}{nwP!<Y$>WZ6WhtCXvu@LC4(L)0HKjB|2cNox&^hbaOY1$hUQ#mEl3$<=+%0Bq+wZS4w9aN+;kx2Vud~ko5ivY@2|lEfGt?xZ+|Akv'
        'HW^!}F?okFVG8ri=gwg~E`}#9!8#STTAE9xhS))o`py8<z39FA*h<MR#~58QFroXJeMC)Ss!}HtP-_i7%N_z-^DZ0r!L}<W?b%l4oYE{U2~Gk*>@`B+V!kha'
        'cG5D>@Erl0Y7|n<*?Y7ofH}UKQ06%~4v|}d-LcHlkcR#tis<-k&V~$tSELkB_*mFOwKf4Cb~%^EwaIc`KF7uy6C0^GnK;ukaevkTY;|^+S~L#IqY<36<0-AT'
        'WL;7kM+o1~9)}UEeKh^NcGsJ(dwbxU8{1EyeF*$rE!1o%K=D2R&9b0q2(d+WnY;8EU)T(_XZzTmPnav0#hB({MUYF%ebU&HEN#q+e1I!Nh^EzK0zm+xv6U9M'
        '5JP=th=WB2evMf)4~Eau29%6L7HXloSe3N~#d;Mi@->05!O&_H$pLE(tHXn%942w$*t+kiOKg!?e2zFhI^=sPY*7$wdE8thX6w(<Dn@$=xQ5mehtjwrTi0Zz'
        '2r@^G*fA0RE~%@N8Re9L#T1LNr@$%$`d(N`1hb6e2Mt6-a4R7Kt>~Qv;2cctoFU<M2bbmnFKlWGvsovr^#&!>pN79n5$StNhd>E1g<Wt0u2^d3V-#t|gLoo('
        'ALnrhoU(($#FmwyfZtl!%fWJUEWXI_ys-~{RneqU6C1G>*|hwI5P%nCJ=24+Gbg~o4FNu;i-bZ{(Xq(6CTAgUC7jR}iY&>uY(Ou5%g2t5p~J1bMd+>FM`2r$'
        '8O3S@5TPgmgoQdNQe_tw?+qE`6#?>ScD1k<zLDDG;&30X#5rJr#o!k*|3$Q}Weffj44xw>;6TTQOwK6=m#PoN%L0SJIU%D29T)|sg+HGMy@^=HaY~%E9D!*Q'
        'UY6}dYZ8iWGR}<JSDkg1_M6-+_Y_bmd}3<|w#*YI-hl&WA%YKY963f0rGY6Zy3D2z5zh?~ZYBEYyX6ky9PlRmaz`zo7X6(fFHhs#yW9cGvecN+3FF~Hz{{H<'
        'Uag{`Kw5_;=4|431J4RR&x!B5c}xvaRT-HaJmwxu;O!zYEg^O;GZ72E44f65fRx45^xoy~95|okL+A0y<O6&xwJLlq$x13<$q-JcL7OrV#y(K2${$RZ{g@6!'
        '!F_8u_lnuf3>{#KU}{s)7WvC`k-%<BSUh@xt(m)kc?5+p?6~*)(2NDZE5LUAhd|?P;x3G-MuPPYxLb*Wq_{JRAYrA&1QRxZ=YUFLs~lHJmfCkEs}ulKl&Z|)'
        'Xt*_&zzLxa6}Mv|KTjaK@jwOG8Z178$%NnmXQ)7j@+K=Q0+e+KDYzUJiqE48LH-MiP#wcHOAIh7{6gv|9Clr?AmbVwaIK(#Cy>Gw_h8~)AbQ7yvtq3{4|?$~'
        'un}B5N2bWyk_5yXrOQA}6Ovi3PH79Q-xs`c$*CB;#!H;AFU51vyeF{U2kKE@6-T}*j(k-d`OPkl1h3S848R6BY9dAi(};0WgnaT>wo)v)Rk?GeZYv&VW_9Gt'
        '7x7Seq!#fEqVs}}$R^-IVBnZt#9X<PIIlkP=)NCY!$b9v5DChPGE+Xd9B0-??#S9IH{98_bz*nc@J<UPc*ZW~i$lrcB-WCP%SwjBlwb^|`-CCDeJZShU@UY?'
        '4;B4HXphI2hk41`CoDjU5LG=<bp#3@&BO((gIf}0$=zGUDF_#VGYlJsIV<(`1R*?q2@n=ym8`U8au3udpl&Ms5jaQZ=OsLE9mL}@c*66|48AD5p8{Gq=EKR2'
        'w^JE$N~yZY!-5t0DzWB?7?c-L62LAstLCbF22oDBUp+Zb$tz>SC0+J8Gd<^%m>*FyHeHa2RZ=Lh`H4ot^z4FDhDH-!zyKpLkeNn6@CEjc9$^kW&4bn^U`pt3'
        '1ovw(Ge=H&wHA>%5)D>ftK}$0PFPTjX^UA_kVTxQ3VfVd8o@%USUu2y#Hv*q!N}s2#6#RZS)pV_%*5O9Xo3@O9Jp#DDzHa&N|pQ;<HYQdUCJur_l~?Rz;p^)'
        'hy?InsHCM0?L5!dl{tvf3YUSIgg*(|9`HF6DRNYyR7=P;npHSeG_VE?Pu1)CKy3ubL1&5CyE+4`n!p4~E-CwsUZt6}k?aZO5ouF8Gn#f&qY_q$uvyUDtlCH?'
        'w!(0x3<%cxKwW~!J|!Nh@M~6?-(!oJD70Z7nfTo*5%mzOqVB3RP%({L^&J4(XUVnN-k8WdtJhAkuWH=y6nndpJw8bPVzX2*7LFfHLQ|`^^8L#1btT**-di~?'
        '6TwxUBtljbVwvfgaaZ1}sG%x7CumhcxwRB8RG%RbmI@(LXc8-gUI<%F|BgNIG!Ua>zhx$W1QJqErc)m;Jx5ELJX-wFmm+r;t>TE2IR*};1ph#)5pcwZgMVSB'
        '7jr6Kwo)7nAl$qCR2qrVLkqf+M+6TRId2|QYE?a`DxF2kg=FOs)l=b1s&5f`5ls{e$4RMNX4N!QjzF|t$7quU!Xa)G!7E%?YnGQ3XvZ!Z$3e}>gr4_5VB0aN'
        'oY8_^8OdN;ZmQ5ivbwE~C<yK?mt0wIv!actTA&hiS&IyHUcxr1lI*7ne$J|Fnl^#5MATYoD{!+~<(Y=>m?9CEok<v+T7tC^HNIiOGsxFDWvNNvs^*wvvYMz;'
        'M)gynpanBzEyCs0+eKa6khteDL0vNy3xVRj<JySi&*{a<#TqKexpMfbcnN;Zv?SgnR;W69?yA*jh|v5*@&gLb&Sz%ylh7LVgv#{$q1#j$!RG@-cyCZ4*i{cG'
        'oNHY!H#hqdppN)Zs;H)%nOP1IB<PVEb`XWPM2Q@r-XIo>$i5hTqJ;Kr1fHePsGCFx#wiDuvcrkgKDWBxow^W$QXZk%K2iaUN)Ir1vwETi6?B}1R?fUwF^E`*'
        'uj2oTLEbL#5;3rGBIIT<Fi~|FH`okItJSQMN$FW!QV)e1D$LSIZz_~QOPVr8vuY#A&#AHrmF;#fD4`+Ix$5VNzq(~r+=Ay4V0%?*yj2etA6IfsxER$1Fi&GW'
        '%p3PBRTt5-I2CL3Q}G^I;$yAqiMksU=fjA#QnSsjVo;vXqqS<J=<^CALF!64EwQ#{hG}@>jy*(4J==8=KCj^s0aY?<Ctfus70z*mgxTS%vdC9uk*|st{};<5'
        '%AXNCr>T9JFLw7h96((=z^cBO=@o@9>IiXa$n<_5t$Az}57b2z#Hv@AFwct}+VMSJ0h*=A3<ox^ne_=9e{2yC6h^9&WiYg<Ym{BjER5U{wpnGky>GjZ=hhnD'
        'ZDE9XMY$rL24U%DVFVi1)I)-6Be1YS?WmNlxE_%~PQ{!YnMMqvI0G)u&m0|jd<kkUtjfa@VR-^QJ5Wq;rOpzwQy;X|BBi+jbyusEG4^@AM~{f%$x9%ffD4qQ'
        'e)wcYn@Y3C9@Vp$TUHD|FXegXFdmn~lh$AtNTyVm(v8rXcRV>lyimeatZC5#1>$&RTBat&REj+~qNER0QteZ0+#EK*aFuXO-D?VLZe~fw9|KkgD{NLe9)2gH'
        '=u=Vquq{<Wb1$5TYEUwFQWYO5(@cym9zCx<0;-D9YO*7nDfgtNCDy6-+1AbaNL3k-2qh{?F|8rPcU@Jb1@K9J=IDs#krd<M1~i^xow!C|a1mbVP_=29V?dg+'
        'A<7{%&cQqoKxdlxD}22(C-mP97N<a)lT<CtTMk@vIkBh-HQJ#Xo+3=68(zJ;R>ECLcJx`Du~Pk+Q)Yr+Oe!cx7%XR=D^d<B;}GLCbG${`GPQjvXTYCg4Q;TI'
        'I;Gc?rkLk?n}R&yuL|eE9QeTBD)%Q{jjY9*BFaLJ95rwi<wH#35_&*OrjaQ2<mZizfQC^;wk}awiEm`26rOtcs-W2}jwHQhprlrXXl6A^l?JC~78r!|_Z`oT'
        'sNjHO)-;8M70MLWrg6SW2d!K}j4E8?-dlkhnL)G&pQ}o7COO)<b?K&JcEFT{uGyMXP+}>zj#p+M_S^_6s=ncbBR3L>7qg*WIdwH{s@cTP>;`Sq+b5C|1vOb('
        '8m2U$+TiQd>TH!pl=t#e<8Q5ICb6pWqS-%H(W9T&vZ~Q1_0AVf*(CF<RH;;<KRFFoTJ@7U^)zYTK#MT@1j^Ko)imZ>dVHI8>8gII5}MCN)lRFfQB?Q|N-h@-'
        '+?nk_oC17KGa2ecu$&|w+KEm8;T`OmR~_knN*1OH547u~2uO`Ut!p4THM1E9!lS<2sCo2e^?O9f2xJgBLugcPnb{8nO^iC_RMdBG&yB!#MI}3&GF5Y2x@M8K'
        'ps^%-*vU-;o`Sws6-4!Ub0c6!*L+Lr9EMdQ;v5kG`bezN?bkFYt*m|lja(J0E}|LMT<{T^ap?6O*G2HEfTcnNZ)J$fG+l;ValXx)BO^*&a{68qmpDc1E_gyt'
        'R=rIKz07QGC)Cw=uv*-+>)jsKYZ{Y7kyQ;eHMqf$Vg_~^@rFr=RVh<El{K>?7c&pfqMQo+po)9cXqFT>P}M3+6#lksRYm|6Xj)b5Z#fUm@2Yo0N~Y$gnf|ND'
        'g-ZLU%)M1_hTv)=pl`QFLY(F(G=wMG+0*^8)TuJUiQ`wK%elSPk~FNYYfw6?xu98<5q=eLD8038Pr*590FYd#zK~SSX+5zBVsJ25^Ck1%s-O%!I|s<l+gQwO'
        '2fvzLs8ChLHTytCx>QO?(=@Z$tmjnIZn8gsCHZ-EG7&tD#3)1ynq{)qP^y}O;UlSOTFAP@YfMkntrDjDT<u{wtg20Btc<{{RD((*ELAlzh_^)qoanfsK+Rt&'
        'AT(<u8h_DLImZ&LM1$I{D(<onDpmF2Jhe7*<Mmu`&bFtU-RW?0y7-u{M<<_MEA<sV?@t%#)m&GLxPHOgm%iF<x^#JT_{n(kdej@oPEXFp>)*T?ce~-WZn6K~'
        'haY_Z<wxIs`N4ZHzq$9phabJa_u=pDednVO|KR0&-+TG3y>EZ?yWjf#mmhp@@3((v?>pcA-iLp<e|?wD>3A~e-E(?Z*yRgaF5S%iO?Z0~?M1>|LGPf*8FT%0'
        'ZlXW7iSW=Sl)}LmsLZNK>0jd}E)(w$ZzBHYpG0(zZ6f_Iu!%?2DchTvs?8b`QA!J@D@T4K0Q?``#Ra~7egnQny<PJ9ig=M;*gxI885i5lo6YHBH?qprbe6=z'
        'm+uzTTM&oor{UsdliQ<%VY@gw=A*-QbNboh_~hu5X=m$UyBjZFi+FaZTTh}<yEd*!ZIV^#s`D#Y&}KEQh>I=+y?;FHc6Wue|7Q4faWd{UtFwvvh8IDvXy9&T'
        'dc}jocCUQs`MVGo!{KUi@fOU*tdHw0jEnJj^ZH~s{&?}p=4gAl#OuP}jdymQAhS2eXQ$JeZ)tMyDcsQH{j<XjDkO2O#!oiWO&6=p@cQs*ce+_Fjt;jMuXGe='
        'k5hBJ!p5rreSfz+I-b<zegFLV`}x`4`)%*#*>*hH(?&OkXGdqdy*Edzar;|)<EO{l&2n?P{cP`KJRUYD<7#icVFly!%a>{HX{RstJ~-ODTG=-y**%}$FRGjF'
        'PEUr-;pyH6-92QBFZQ*R&#&Gwdhz>(M6eyF9dYb8PIGgJXcoJV2LfiT+)o{wB@aEVd>F$}YaJ7oGx!m{Hl!GaJ|5^jBFiDI4@w<|<=QWou@mJY<4akbj-TGR'
        'ZEy#vul%YWtTpQt<FG8jrR9OI>rs(BD7orHhwC!9Wf|5(fOL(^arALLhIn<`-O&~+y>aIh$2GjeuUD}gjD3vtV90en3~sgLhD(hLt;XR%qc=nWtL)ZeOv3>|'
        '|4I`dS9d<)%*Q{zac5W7@Umra1Kevl=sirUgLMgOq9LzwW6zD37|ub=h$W|W%cEcQaXGB}>R`OO^O6(4zV9_){o-H$>{tKv^Z)#}pa1gj|Mb<XU;W45{OV_a'
        '`OCllmoNU|&tJXz;@|)Fi=Y10FMs+Mzxca<e)Z}*D)Mp3&;Id?pZw(fW3OJhytt6Yr2@S;{_L%Y<Tk?Y53Aw$^p?=a)jEguSXU(;tk=t$M~*DjgW?a`Qtz-p'
        'Qscq;z=f42S(c7)dx)6bs&lh;eVi8<v{-&TE`N0E5zEB=^V*GV$?^^gJbT>_MwBvXBx!(lu12L24u(3o(G6*t$FaeKYt{Sot`+ei_`JH{4t(;XLlj{`&&{8l'
        '!@$uAcr|Q46Ap}@j?1$P#JP!q>$B~4A+=wEwI?`?#koppH#d*^8@KH8{L&Xc++DtI_>SR9FbflN$L(;;PjBo>FVrp5J86MVy;J5g9N2$-c5-yESxne-e$VM$'
        'v_H6Mtv8<fW;j0H9KK$#xXpTV_2da#zWz1-|1aGGbLa'
    ),
    'solutions/I003/003_003_large_03.json': (
        'c-rlpU2mP)Rmblu^*dO;L{7TjUkY4QX<CXplTkYKhEzw#=R7BK+7sLIv4;uOTmY&>B|u2razUvOH%N$Ug!nQ{+mFHT|Jbn|dpY(4af`|%QR4VK-p}4^uk~O5'
        '^|JSmzxtJ(o!#xp{N!}I`}LjO)iB?#_cz0AbGVpqX4}Kf>B;)=V0UkP?r{Hy!{TK9=`j0rzBwKE0r%KB*J=+f*4T4QzB_;R@cytpne88*9xQq8;B>P&`}WKE'
        '(Odst93Gq;A8z>GAM5`+Z~ocQ*n5{>_g-8}z4@GcO?}UP%AI}rgS~f-_4c^6=iZwu*|p%(wU1&C-Pe$FsQs3){jFnLGt)n3L+oxB!@>M`eTcBP+hKbtf-|Y6'
        '(tLBd1lF5M-n;r)?ltDXKc$A+-ukGw*jY*Fv9_G+mG>R5w?CSld~!T&KRMhiFLuuu>+I3tv&FD|ds=(fzlx7r$vMZ;tIM^Pl7>evUwP@1@6VrKyow32pcH%J'
        '$#||P-+T5wKRZGco0Hc(86KlbIhV?g^z3uhfO{8udR0yrTkzvIUuf#X{E9Z6{d(&^Z|~U6y?V!Yu72YOd+&I|&7bxU{)T(L^S!>oeCJzlxctx6m+h`!&0pTJ'
        'OYS$YOaEWraAlX?eEIp_`?N0SLoXhT0Vf>x?XNx3g|>X#bypjve`)pCh5<ri>$QSgv4n7MIX$|^ByP@JKjj^W8eDD}B=$ZB;~5uQ=^>@yL#uegcK><ZbLDr<'
        '!j^gzCf5>c^(ocf^F(=FleYDSYYR7pbA1*Mi5VrP6kATtr|e5Nl_+M{Td0Zkg;KLM>5%w5dAw9$dA*jK<AhYbOEH%ma)tWjDMoweB=mxwLiVZm?u&E1SaXm%'
        'xQ?@jALWpuvE1MygS3Dz^_^$hBqg|yAnq{<*Pv0|1$;jm<!?MQT3UfgR+d^&q}EHCBG4PVaUV(CXA;&kjg@%u-UL5Ptvwi+iiP$VBwHqyy`?1(@17er*nJPh'
        'v_KD$^3ta2V3Wbxpi(>|)rN>*g0W9jk{DBm{b%vdTyG);%Sf(g2c3nUMq8>i*HoJ}DEeyRELs-yD<Kqgt&~YN=W;3xT!gmr1BNtxk35$$k%rf!<tA1kPG75Z'
        'xn#>6T*JxuSfb;h#KuhnT`Y-(DU<?Ivt{&PhZmO)K`__b4M%q7wn7QnC8jBX^<-=bgG3aW2!Jut`@`UxQ<jP095A|SZ6u~hbk$PSYFe{aKwufM#Kuz$h?Bf2'
        'i6}tg33Qe<)`{*d@n#r7A#Mep(oG2gX2_)}G_0tc50+zQZmlW`LMK7$YS~uAGz)40(Bn%dDg-EmRR$OfXcVu+zE|ep9i)KxwIJ3IEs4iiT*8+ZnPD(tjagzB'
        '_-im9z)6!FT1-j<5dM!K>%Aq0#2k1kMEFGOCJ5jh9Qe!L@K|jYnx(9LZ=*O1?&KkvtYF?3g8wX4wR|57POP}#B4K68<UbJ<h(x?7v(|5!G$AodCv;Z~-Rm^;'
        'h3gc2Dl`GER)fK>1P2XFLaNQy4<E%q!Qg<#S5SP<#HOazcsvsLRKq0nO=wpyp|y}96VWg?mQaE=m&u9@XA85cyfP{uGn!&K`37SFdz6d9+<KZMOYe{&Zx0!B'
        '*KSyPjP4-^s6s)c!Ne}mncpI91-9P0wUV3#zTknc<^6###udF6VGwPr&Ge(_B3g#R<SYVj86r;I1$ceIXXa|S%A~!5X{QXi2QsFi8j28s%!H{!Ypk8*W5OLs'
        'vL9ubv!%75L<esio6Zk3YrD{Q-jIPmzzx8kW?OwEzgZfIM>XdlMvLVD&?Pb(>lqkYR2<|g^ecJG01J!;1c&M&OfYbYZLt-AFS>-6U{g&gRNNeVAoBowZw5U@'
        'eiRgAmRgAw7D3F=dA$tgiywJd@P*T(z!2<|j5T?J)2zr7bOpUiH#Hq5lJO`a9Oyx|#tG~&=m*ee1rXC{1mb4X#KwS7h=Ro!eMEzhe}feTlc57C4&Xso!9VXz'
        'evE%6PQ=A)wOGX@^u_Nd%oP0$O}y2Lj}U>&kTKjz0A4NlWej{bz6!o!k_Zf?!$exb9QZp;b7chWK;|gNif=bq1YpSw6V!~q0AEv@%99{&d@6j04UNW13YG@-'
        'g{$OT!h6EsaSaS7JHtWZ%!?gm%8lld*b8D-^O1}?28S>sU&d~+Q?#LlGp`NMPh`Ka$}0avv=Iav7Oia32UJG9q9tp)K{JtX3@|FmW11k$2=-n?JaDY2*`$er'
        'Sph$ZJC**L?kp()Cd`qs6E0ZjiX%~oTLCRlz_hQXIifgGadM4*ig{sB=vs!g;xU{Z&M0<eAM=={VBgFsz*oj9PI6`#&1cv?krVWXunB?JI}!Mny49COlP`-V'
        'UlvXNj~7i;CKY!e$b=P^8&wlv2b!O&0?bgttyL3^B=qz68#wUPvdO!raa-Mlu&124R|smhO9Qpx^V^u?2y!x03Mcnk{9V(yrEmg6R*Xxe%S&pRS~s~SZ|e=$'
        'S8j^u+B6=taDxAIOsaV$XJ7_);t|#myOO+0^m{Wzs9yQMSW4rGWL8et4|qe?(({Cf>^^hQ_)WoBBZP(HwQkO!M3@&5Q--<(XD+rk;txrm7!_ALEpEJz6z-mb'
        '<JC-~opGP$%=i-(D}-!u%(>PHjN90Xd&uEFQ?S$f3iShoIE6qY{IErnpb&*%iQh){#RXO?axPxWHZ(Jo@yedV;k|OECPh}r%!kPr0^(evpQt3!E6RoGEBN=x'
        'ESrSh6jPw{*)E&t<*Fw_TZ@_78;b!dFDLam)!zNYvI)^3?3szi2$ot=St~92szO4_*{qq2nN209npvBJzh^ahjhP;VF)^D|3A$9Y^JDyJsxc0%5=$k*!b%Wr'
        'hAQYyLDrf0GWrtDv|X!&M8rLa^Y-NP|D<Rl6$+q2CFXHv2%)rIZK0^vpw_KwrxM087i%qQ1v3(BY$Cge(9~7nrzJ?oDgi-~qWi2E)vyW`t;a-jZkmW$u@IV-'
        'hW2-sVeMCuTBqKHIhfYO=(dl4@WXfloSKzv#-gAPs)_<j-cEvo&U}Q%fP3v`1%7;{Dy@PYm#)Vq<?RTX`5^>Zz<<PLB23UUh|s$-T_I(24(by`NKUD&<jqLE'
        'D5tBMwglrIxNHJ!hKg{Dx(Y44AP`OoU!ameF1M9UijXBG)FoIcXxC%z&_5s?jl<hcOExLYR)Tpf;hA|meqrVz<Q8o3RV}*s*h*G5(yspi+!6yOQKiq*z&GI<'
        'z-@j7URKQ#BpxWLc3)J^g{zxo6VM9Zi?%s4_ZI|>9hx7YR>4iJn&h#x#Zr}JHvzu-F;S#uTeYT|(8VS)lbpMf<uO)sAzrN{F0<e9J=Uy)67x;Uh7W=7n0%a1'
        '@v`i52+H+aH8M#MFATxR9X?>_J`oEZ703uGAEk-#i+hTY7ovg=7FeWFToMuDB*0j^JcYs%3h{0w_j<C~uL=n~*R;^wrkR#<mMUt(97`5}S(AWs0`5t9al(!s'
        '?YfC_c7h01HZ7lBf_gQ?UZE(?O)6Ta+?3_)DtNkXvfrRG6o12zN2g}bAc4<by3gjA?PNsGN;7xWP9>O!Mc)j-D<jD^7+n*7?CFC8K|HZCJB>efpM#L9Rt3B3'
        'faq4xo7GX%cxW1AsQ;>T_6*^x@N!GpL=;A-X_rkP7pg|dF*<c2n&mmsK80YZj&-7GWfP@YWw5H^mSjcps_Ns*KsKnG(V+!}=iO2GHwI949z;oBmJxv;0@tZk'
        '6Q%#b#;$sEj@F(BI5jL8jP@hpFjLEkS*R}Cz`1NZ(>p5=9sojo`97;AA*k;xixH$y?dA~N46MQTu^BdYOOonW1z1uQXY#?y2xVMhB}@%4M1&R6RA!kypoP1I'
        'LZ=cee++R^lZtRn-oh+dR4{sMW$5xdW+g57gnhB#GRAMy$|j+D{7V&yR{h4BgD6w*t|KT+%`%=g_Uoz3fpz$5L3C@1egQ!h>nAo1WrV0!BPA7uNp|(fMRktK'
        '&<Hrp{%hojyG1FGx`_Cm)qSGg$IyX2@E~04*8Q?>@@3uR%c{n2Pu&DR95ZeVujt#2{9k_z+pBR*hyf`z-dZ=ofmEkVvx*>bY8l{;Y1~#fDG@h4W@QzS+`<>s'
        'CJ`F60$)_(l(Naa)_&J4ZaZ&+i;hJd7d7Dw;?%myHF=wLlebrHA2_)-jfXvOqRwNnf0tD|F;kC0+@EMCIXsZ7X4!-vZjb`B#wpih6%3Rd^g-DMb-|X2b(42b'
        'Vr+Kv$tATI;4P!O<<Lut>O1htM7mb(&@rlgIH>bVdNeU9eh)$1JqZ^ZzoC)^suh&7wCfhi-ic_nNborE#L2boxQ{6AGYRXNUWli&BiezuvXc*7Jb~*eZc;wp'
        'R01W@Bh<2pLbhAZoT!^w-NHl?J(~^TY+=hOLXoSsed3uDUeE5b%j(9pn$;8|^s(p>Zm#3JCKWQ~+m#52)r4AwpV)YEIw9@c)Y3`OdBd!;Z#rpil}^;|j>Rc('
        '2{-FE=fx9HSkRZuLo3j9oJ>&i0l3Rk&p}k5bp*VMM5Bqx(qo|6cLKwTX$Ek@?rB4cPD$OO%9h!^jq`!*H}$Hg_j%$(wf)ZQ9kEWd&uA)|>YeRKxCa)J&4hxE'
        'DG`(KVAMHv>&%IIuXIjGNr|aPPH<duzG@gPR&6GSF*ie8sY;qvT*2m4I1DH(C>hM{Vu=ic_TwOxMW5IisB~_S&4l1$x6=1zOsW)OsoZWhZ;u(k@$8Z6^i?65'
        'w-1~sYnMBVP#ij~bds{p<^%=$vP??~`K(w40DGypIRoAL;MBpcI#4(3Cfy6)3tOV5f(Pz+j_STZ1=vB$^C487g;FZVfd)4HNvc@GqZIOje^%Y3>Qt2u+dy5y'
        '#N=+!Q4VE_m`e@K%-jJ6rIhi!k(v7q>eFoFaUd9pS?t6mMCGDN7$IsJ+rg>$)OE^0*G*VWBA|iyLHBGxhKe_{U9Ge>_GGH~Vs_OlRpud?MGX>Ds()vQIi9?0'
        'BDC;c^YlW&L+VhM&M@e-nt9kHs(7L86hr7{*`%NhMR{oTj=#^ciCp~HrZnE6VuC8l8h}%_gqR`+(-5&Rog$ZRF_2ZTRRR~5kW|Q&WlyY|=m>`<%4T9=-U9aA'
        'l_MG}&KQ|V7?P^qs+s862maR5iJ&fjRe^MxBlL;JB@e~lMTLH)LQTe)eP`FjZgiyH!d4(a9WGw~#%}hv$V&i_0bY@@wrQ1<qIQMxI3tl*$Yx1VXR%cUYY~bQ'
        '%*z3ogF=p`z5*PY6&Q(b6y1T-$FBMZuAE>ess|H0S|tyCfIol(HT5x7TiaC&^0;@MQ?QUHr14BuQbYz&w~6OXsz4JKmQ)qX_IVQ?7!Q3*o6RN>aCI!PMg(vB'
        '5fofR$R%7&0DUGFPFNumR6UpJn!%C!+SJ`pbiCJPtJy}nr7%G!A?yyx5enFtJo3|ACKgVx&#vrp*Lgkb<^u0~3sF5@I*HuuMlsePN;GDvV{_I)VI4S$S(O1{'
        'a4+xkz=@8GDTeAg-)}ZHc^z<O6P;QSR2#5LCqaEMIjbEetK-dJr%h3etU&fZF}nj}2HDlIQDs3UwJp+WxTkVECIF{AqKWovtV{0M*Om|_>9~{55Ke5~Rlg7P'
        'UI#!*GH0N>ABfq;gHSox<p?)MQy_slOU#oV@*!2n<OvYlghbi63sDBi_y_=kZ*l@3ycb5}^x9bcFelLj{X``y=a~e@k1fID!Nx9UQtn$expD{CtJBTNdV4ZI'
        'KAC;OzlX=KFO~WNqj$##bXC~JEG{pcySPEDxA9H^oR-&J5|@uI4i7#Zj$aPC*X-o@bh!NF)v(>pUuuZmC(l0o{?q5*e){2)r(fUs@Y(YZcAkA}=cDJ({_yFO'
        'kDq>X=iAS}@y+i%{qW<R-~0WYkG}o!v+wR+j<P-(j_0}yPxp`IbHsk*YHlvVzhe<PWv?47bktMrBLAC3Jb(J#Z+!fn??2^>Z~oDfkH7QmLoMlBTEVxz@#N#@'
        'zw`8??|ty(4{lvZxoaWeox4HE6xH;mp6n|LmS6L3<hvFT-?a$q_QGHPB4W5}5$S%5fRpCm&>GU6W|7}z7Ql>-w22WBRsF^`;=IiM`4s>gbl>IWGUIs;ZueyU'
        'YM5=-uhu8C?Z7OT;{f2(d2wV{w=K@c?}qd1FE@w#^Udt=h##GA)+euLN5_Ysjw@TuH{0R-`o+@&4LwSx>4Jcwgj7l4%~6tFCbV9TGvc9hIqx3Lx7+JN+I=<u'
        'Y<4_s*UQt90Efpw51~bg-l;s5<M8Oha?fs9oXroGv-5j7XOn(hmp#sgqxH+<`Ozn{PuGW=H&eW<3SPNI^cb1FIyyZWmZmYr3-`Nwday==B(CM~>3SS=wp`C&'
        '9vp5@){EKU!RGbZ5DFl5yA*TNbz~Pg$ldMY@MzSN5B#G?ALPBA58BSt)6H<aqm`}?P7hDFJFgCx!{&E)hR=>R>&5zH^LpoaIGV4Ihvm*{%@l@5Z|>~e(NZ7p'
        'e0aEXF}1Ia!h1Acd8$FTC&%;k!O6}V<vn1Hk9Red&o8b$J^y?r8El4eN$mTT?OY!qo7wi0IW%80hm+O8&*$Cu)!eH`W{9;eYv1=v{JV%7Odd7aU#=YAENv*O'
        'z8c)3r~Mw{8;##R89uu*Y;gOjFa5Iauduri<9wm>%Zq(qS3}WxFPE1%tF$U}w<z<~T+Cuv41<rW;mWYv!wqJ7W#klx6`_z{Eo0dqI<wuM=enBD-EzTz3)L5w'
        '!+bxAHv6{BZZ*U--zR!rx>nl7$j5B@@F!PBc4Y<8UIaI9!7t_xm09kuN?3&+l<^9lffp%-eFz|cm{u(he%Xh`eASox!^Ox8cKmYOOThZYzy0~I{`u$s_3uCb'
        '<v;w{ix<E8&%gcE&;II{fAg<j{NrD|c=5%5{M{En{p(-;^e=z$_y6+Z#Yf5>^2pEr>5HHI<m|^@yl{DTE{!(|^!VuYdlAXo2)jF9&W}#s68f-Q<**v+vc&z>'
        'YEkpRmZiF1{C-=Ew+FEP{nfq;OA+~nngHjD&zGIS+U0hhgV1d8$*}m*Td!Co#?LD^v<1`KhqK33-yfF5wYo8D?%0iin4Y!Oxf|R(E%Gp6*Iq50p<XKDZTNZd'
        'z%~5jTL&n@2%qaeJ;Q;+V*qQuc`YCqJ{uON=a6$11Xrh<%}i>)0Bn!(7_&2#(rT`5_1E6A%d<xx|8V=}2IOmoE5Xc6&>c4OBffiORsOMh`*h<;C!S1~d7a&t'
        'r^ko;>)D7sXJd|6-2ULIwO)DatNGE<`rze^$*ouGi#Lzh^3|{K=f450m5~q'
    ),
    'solutions/I004/004_004_medium_01.json': (
        'c-rk+O>f-B8NLU|e<1cODf9i2wuiz|jTW_KI7Tj&K@7>E#DrQdmRwb8kV9JpXn?jT&}$D(gQAxLMbAaiKU2s48GVNPMQO*D2uOAhk!-AXIeh2+exHZ4pTGZJ'
        'l1$ppb&GcLVKOPbYpbmGY2D<mPTQtlbX7B*?DgxK>{Fk2)wxg4UA^$QfgBJbCFg``rl_z|@#WIYw_Tbwi)n#X(?wk`KR$7@EAR7W+Rd99pZzSnPu4F<ki7Sr'
        'zn6bL-`lyv8fA=?#4@J2Bzo`4C5_LRw3=HXu3a%kNv##<ikg-5@Uq-u(&m2Z=2Ziyw5@Nq%J$ZCqL{_6gj~t&-ry2GB9_qbViacsk@KqkEbUI`zCCT~V(rM7'
        'sO3_Bk^A=Q&V!8z<4jx4n2}Ua!nqi1_23itbQ`HF3N06WeDpC*XE3quE>{bQWRxpGg{D$6u2(BVo(%2Zxc>9?A3<O52Ju|}TzQiubP&(o2w#iy^5^;98|3ZY'
        'P48G<bcZYQwr_@_C)JrdxxpLc-o5em<qf>C{_~5yyUZ3M7;>0XR16_jtTOc45^V|B!g65@p^D$y;{97}u&Y&n7exmVXoysBA%)ap<fhkDj##y`!+j<uQOclg'
        'P==0543jFN5aYxeLO7*LSWA@NUBiXOHN}|1Wx~Xm+`El@bUi7thk?FSNE%sT1=p4lZSV^h>oF=^SN|5`Be@|s=T>VpXie~{@2y}k)50VqQV44}G1Nw)rY$AN'
        'Gos*G#5J;nVn#?StRMy>l`u0dl`RhrGt4S@hS1$qw$^f}sS#MlWvrN(#*~tnK~RBFyd9^3;bGR{zv0>phyK<JT;q~7oFT+gNg^X!DiN+hQ_Ml8?yj~dtPk!r'
        'h!CeH79?Q+2cVVZ@PU+(%vaVJTvHSgRf@1tl_dnx$Xo;XV0g4_fGD6JnhY`t6`&&Z4<~aD++h?Dpn^?fRM1dcY9y&bprwsTXH*l!A4{aMvAQw<Zh~Qd#RNpj'
        'd#x+D7*<-87Da}~ibh*2L)r=j)njFaHcHVe6s4iC<hZd!aj)ixx<=|K9?MtcLkOxMLZX6Wb;X53#xRA_6AWcKuCiewnp}YU=pZN_6G>dfVWJTfosfqP6w%XI'
        '&Xh#b0AV7ucUM;|0AP+FXtXyiqs>oag$N_fhBmd^8G6g0x<tyO<J(c=0+2y-L&6>m{^bz|35GF&o{FMF=|&bvBQbN)nP7lcRF4^%G<1Fh7!hLl7n5$`0+haj'
        '4=`1Ca|8{EAj#3W!wlf&=3(_3QuZA)_>LL8ZDt@avM}?FLJeCQ!_a7*=+TT3RG0`PcO*)G^A4}22B<j!42i}hHC{$;dR^xzH@LRNy>bKSf&PLP1&A1cM3fr<'
        'chP`fG$4YFQ3FM|>4zFv4N%rtZg7))&;j6ExJzSPQqE!^2a9YN?OFnah*1D$NBx_{N2viCGUx+_F({1T;(oaS{DsXZkTLuhiCO^LmIgir$06?`UJbwjGX!A6'
        'AlJ-DZVmdwG5!OpLmfpJUEl_oO&Z9->fw{TAv*x3mt0BkLW+sYMv?=K{VfN4(E)+$7&!opGeAiKBnh)vMacos4OoFDph%Y9Avplk3}Fa!7$_x{S7A#kP2lEm'
        '78Q|3rvXGXMZANdD1mY8ps#NL1dfdW6(gB#88bo)z<&h7(1?=o9VZ-#1|*LP9K}yG1B^uqFyN4YS!2>sD}h!E0|I1OoE=yam<tk?v3ss8sX-Az#|&7Rj+PCT'
        '0Oz2)4Ay~0#GWJoylVmM1($}$1taM}fUQ)54hg_}X=3~UZANl9BNVQU@&kqLpuso6jgg4sGzhK3gvZ!Yprx5u;wqRAfNGGP;h}Vl90cNvc?W(=DYti6S5hkQ'
        'c(e^9IC3&JMGX<OAEBrnFk}{C2bKhsZv(!!V_MJBdXW9_bRyJc?1`EPvjqJYQ38n(k-me51Q(;Azymo-Y#cj4Hwh05&_5YEd_*`!aL}Bsq@b$gHS_=_hcpgP'
        'C6LRvr3Zs^iL*uBRc+_yU3!YwW`4Pi-lp^>{eo~Ru~A}s3Kcnj0wCKi%$w=CpP%?}zS7MXetYH2x2-z~0wxcR9)EK9^x@&-2ZtXfkB^={N{)V%Jb8Nblfwtk'
        '4nImBKK<cGKR$f?EcyNqk|z(J9sP8&l~Q$n?!xg{I1*W7$aVkNHG$sF1OOHKu51uD*}!gN12`>a(mS$&(VJ}Gw~GVj-T-62<v`qMgt%28&}9c>=>M%C<Sh%r'
        '49+;-Q5*(+%ZIb?%?cxyooUilXFjc~v#Lv54<(Cm73^Tmh$rE+*Y%&SPE$|nCUbS#%y6r#tL`$L&71Syu+r77UmgE0ra^S?7fJvgq$Yvrac))*mL^cBDte8u'
        'YUSq1%(d-xCr!@WMLPFwRV;cq!wy(Kh`}wH1k~hypRUtodDxq}X_2lD>C-WHhg0X&&#IHTo1LcTRa37O+&&^0e4k(rmz~WPoiE<-r2^csm{v%h;H$!)SG~xz'
        'sNBi4X}c;<n`yl|!Uoc!pvl$>3UbIc0@}Qp^(pd*?(aX6d&wh{94=}<PlA=zbkQu@<g6)t{k_Cr%<3wyy81Gi`<biezDUXn8u<P7R|1k?=RxwgNj92&&^vCw'
        '|L#K&+IDkSO}nH*-cDiQ!6c~i#pe4DtLtfSK<#^r5c5GKt0^3lwx<phBxvq(Y8BNaW0@&I_Op`65?HCoofCzi&gZ~w0NuH_;rw3F!ddFGg80H=)jHWHoxd1}'
        'Wh4`}poPv#Ee+$`<p2R9&!{fF0w54X7J$;CRF34zm5zaV`P_TTOV9X5Y}?eR(1B#ZeF+#x%Yv)SThDdoq%NH!MGk>ECY~s~%MkED2Mb9`&xOl0Wd$+HY$VSS'
        'bN};!WTHx-)tnIru9UlQoKs|_VkHaD-gS69QTSX4mT>@TCPitar-k*oD{YbajpQ5=-^$&#s&D`Kt5<*f=D+{?=H;J%d3^lpKYw`j^>1JP{vR*?^6TT{7ytg_'
        'i?4q7@~hu``=`GjA3s6PDlGZ>uP?s*a(UbFF_G!Y8|wr*m|fn9ORo0Ti7VW!yW(_Tl#-QR7m8<PnQQ40GNCg?Gm}fB2t4JpG9#=2ixhdlypA(X3JYOo8_rb&'
        'O7l~ne|BYyTtL1oi8nda%P{nLX)|Adu%U2~C5VOxMT2eH5l@`RrS}G?8Z-&8d7Fr@>z$hg*Lo*Dnj#VU)>-{x*#??9nw6_BLm%)LK3}Z*&9MKKi@Huj+UIDr'
        'a}0}gnNq=;VW>a2QkTo62cNd<FG5`_+~Alr+HZaBX83eql|&N<wYPyl0AKL+bBD>vV%}s`+P9vi$o`8q&xgf2*!0ZJX4Uj0g>F?@Z8q*(%lq%)-~Rxh0AvX'
    ),
    'solutions/I005/005_005_medium_02.json': (
        'c-rk+O>ZPe8NNr#e;Cc#cIxA;uK)+MF)I+eUTs#n;8m--yV~xgJu{l_an?k802C>a0z%@-fe;}sNQg5+{24a8KZB>{d+ge^Ti8nuv7&fAUH#Vk{XS3CeD>};'
        'gTb)vd^c-{?+=Dm@NJzpA#28kZ?bmW%({9!8t%>4jq{H~(beZ6JNL~j;01QT7!!(HXN6LZD=CC9i`98(yDT5iMkN-GW=*sB_{2|k{w~I&ZaQx8*)QVXgVnDA'
        'gga+RYtoL$TISr|<`LW5T}IAYXUG}G?c&MPy({uIFYz4#Z23m~wRmmV7GdP4^%$OL+t6;*TbL}JGm<HS$x86O?ML`PI%&DJQVQnume6V4ev);k)6kxdn{w^H'
        'gs{cZ@T>^!?%vC-_<<5yOQD@M#yLke>@&5s)xD4W<4u4rskB(~;n9aYo50MbyTDR9Fp88iMmog>91n@hl`%oKeXw@vXRCiijf3Bc;^JrLk6o`{jmf2GEPkHu'
        'y+Pj9xA`s0OYX2EZ}Z2t=wW^4Pp<I>yK`^6eR*5nSpD<)-mPWJeoSZ0gpgc|Sn<Lsky;b$h%2tGRobB`^|AT74PK*`lW0CJZcV~!X?tyXS>LN(z9RoF(~_jb'
        '7DAHcQZlX*_HrwtLV^oJ#FRG4FgS+6;5h!z$Y{E;Pj0${v_^5#)@i{wCrbFuaH9<uB$W^tQ@WQ9S1h=}23MB|jsd2WM5l%f=FFXyOq_)dlSC*9g*DU3>fjhQ'
        '%1Yz3MXp(wu!?iT@YG`TYN;jl%4UJF1YbFWd1j4PbTwBQ<a0?(az!@bRH>blf}p8EVOZNQa|E+4TFHb);W(Reg0xtq95RQaw1iIR$P}C)jRv*>s=2-LvYI5J'
        '+8KQBlup<$jF3huia96Nkm{0^OfchwfcA<E+}tNd*Z>}~5w2;jgiFX5Buo^otU!>kLrMqK2g(n9DWX5uFG@@+4i(U80ZVLJJi_mY8D;@ukPC@Kom*fXLZpC&'
        ')SZ@=vd{;)tI=*4rLqbQKxsTj!y-;R)yOq*V>vvgp)L?vpRjR`*N8ad6e}!QSb%RLI)nkvCCeWQ5ULtY&7e^z-mfESMyM&$vFnm#sp3UOkwIcIrwo))snQ~)'
        '0X3n*mCXHLN{b6e*wk3%1R{~@Y|LSvKy`E#OkBs)d8hG&U@BS(x>P^>fR;i8_j9WS93c}M-~r~i(lJ&>%490R0yJKUHq4nt#`G&L%_K^b3}_P}Ajw>X^T}#d'
        'Kj;&)iQ<xIelpfJs#}s_*H_nTsMq&A;d`F&)_DSkON0(+FkD(ElK>TH3}cXhHJk?C>Bke^yus^u0%!$Z!UT2zK&1QegiHFS+S?`hcgqtnmcbDWX0yalO7a8@'
        '0B$1E1F?}h&FFx}Y&`s602@a2qzTt<ATg*AD*`4?bvYKXkP|wBDaEugeFx&M_BYrd0r(`3aRXu|SOoNaw-f<m4Vml63d@q{7}`jRq((aoGEzy3z$Ivggm;yU'
        'aG)PYAQ#W2fayRqxt1v;qb<CPDMk26#SJgUvquG_8i7pDyutLBAQ#f<NK{BANrH@A*nn_D5yUV_60||B0Zl1#`W8t7X#pt1kXaHyDv>fO9suGgd`OxnaRzD<'
        '3=aGuhA<+|UK}B&BS5c%i-b)cv;dSNK9&Q;ac5kz`l6qK%Yarv6R<}0WeEVBP{l^bOE#6Q9ObR!At(wByh_PLvZ6sd4yFeTZ=Df$%M&zP@D^s!r_F1?9k3Y+'
        '9VNgiMQji)Cu~e`bOdlv-j64s*||tY;0`d&RCNiX!ND29amm?e;&HJCeia6AU5K6sCn9nnV<T=%Q+(|-2TYc+55QQFsx4{2l!24M5|z9~mVmATx1w^O!`1VF'
        'h4s)bp4xx|qs}Oq*aiq4g^C72AQHWp9M~CKaBvZMm`UZerik4&I5ua_$YdhHGeUz!puTJ@fu1Y@{97xKL5p0FMCm+0reHov@M~*yg3?OxEzn+tT#_2Jf^JF^'
        'w(cv=W=&VOou78uDSnTq7n?AyD{wep5U(}XN^CBr64y}<>}HeO@v7-OOix0*dFiIJuz7M8+SZ>$5yN{&4?jA5eE;y_y~Fnh504%{7##g%@aXZ;&kpZBIs9O7'
        '|M8DM`03%pCxajUXz=L%lcS#xH&W^@OntmBi&rJ9f>||^t48oQ8DY`UDNZ#4a1mQb?=4%wud_njEEHQegKysouCKE~-Y6C-o;F+gowb5)mQlbomVI|KO5HG{'
        'fIBVyzhbfManH9}Sctdcn-y${hK5~z7P6*3tGlcX(6Wq=(I{6ec^Gem{rpq0yd!VMxo@)Z1h4w0?k=*)bbLOytny78mRH2HQ4~FQO+2v@9C#T>M=HS=NOcH}'
        '>T<3URxLd}ocOlA?4{wEf0j){TbHvr!l45qU<l$EKQP3Ku)jtTi|gRbkIHO$d7t%pJKjuZVN#z={p2(|ugA?w!OgM3)>jRtaM{^p)`c>a0}=79y2@}is*ys`'
        'U1d10=Tft>_9vrp+to!j9yJ$B84=5?`LVf?nDc81Z84tA^W*{F-+!R?1`q7uaMpzBAX-|FX5(2qI2)It`N1GOn>2M%cg@9M8YaG;hH_BVP$BHEzC199wjK-~'
        'jt6Vi-kUpbfBwCQD75XSz8-ah8p%6?kq5)5%JcPiBbLvz=!7QBO+wtaqFImNoUA?d-~&<foXLX8DhKSdg;f=2o>fQ)6;IK<EOfyEJ-}*MkvmU0dO=R6BwhgT'
        'h(fF~e%OU)TVe&v$(6h`d1XLzrSydsjEbC_DuDe7puG}arAm8NXkU53xei4LTvkEIwb*vtpiH+UlMEH0Ij>5o^WcIsxmTw0o|Odz7C>242A@kNklnUatO}BR'
        '4qQ?)tL<9y6hRN4Zb@dk0)#9C^8i_e2TqY?UTIMY2ZtCE9D)m2ol8YhD5|UqymX=Pl`HeGmRum>8@Zc~_3b}?{pzpZ{O6zFy!_Lzj*nmc`}eQD{_5rL{{G_6'
        'zd1gB@vlF;`0}?ezx?9cKmP6b_)*03Sn~B>UVQ%f;<e*rrn03sRta=4xwsXV?6%mUFa4z3ae62#C8}UbE%T}>j0y-DnOyVS77BD1o(g%DGf|?-s9>mNADKYu'
        'Ak1#UxokpNaT<zGcD5)8@>RuxEudbmg^-oYL&;IGLL*BMjS$bBb8kEg%u}I4u;Andz*v|~BEGJFt`}VDpZI8mM3}eF`j?A7FrK1e`Q{=vg77R9vt`fO?t#^;'
        'X|kC11)A*?6C+!sRJ3M0)bH)o<znf<$L;ESQkM!hIwni@+|c+5KHaj4AH<_Q1-u`B!2egYV0bc{j`KR3_nw8!`S)?2ZddEpu4jHSsYfRnl&h<Hz4N@cy!#IR'
        '`!BavXXX'
    ),
    'solutions/I006/006_006_medium_03.json': (
        'c-rk+O>ZPe8NNr#e`w9wcIx{hzyWPc1Y*~#%_<kXYE^ev+nuzhN8LTnnrIJzA`uA?5?2m{2ysC|oDt&Bu-W|?JT;#^c6sea_L4(JmOY-Xe(U{ypQmd+fA^gv'
        'nRLDD=iTJ}WKw$9Rax!Ry2)Lgc1=C+t7bacTdZrcPki22=RQ4m_1xozeR4nuwL(&6q-Dx-Ce(6q=DR-4n)$TAy6L>Gmmi<F+0OrYGws`^#%DhZ|0nA|NdnP('
        '>-Ti`{qpUzy-RltSCQTKt2@G<<!zHL_fywa4NUDi-)$9G*(6~K3^IyaBK6+RHGxaqSfVNA#14eERrhJypSHd`ZR%p{pop;LTK_!v-C*;r+AzjYV~Dm)Yhjq='
        'exJy}UJpKYPX-~_QE9p2qoa>#I)j;Ye}R>2*^77&E#5fr^Yxpco_B+&EMGhS?E3qv*Dv{g`FghZ26<QSrgtnay2FmV?LR}&lj_W!+~5sz@7{R(@&?{mzkRWH'
        'm)Sy<Vgmg`a3V~2b9D)!QfZ--(9|l;grK)JdH)tWTvcmPQ5xkWxuA?ut{G)=)TUQ;j@Wf&i~CGXDXqd@QYwi)L3zYx&NUjj5QJDp;V=>Niwf=(L|RDVMv75x'
        'xy=p?4zWfUZWVU3I;JV5mRl?$lvwCs)wtkXw&6BAT#X-Bf(wJo#G?B$bDxDn7{v@Q7_&rcA|iEUB~{u8!5Pz5N7ThEfk&xe#7JhzIF}(q2^X4cjyFi5NU8=;'
        'Nr_oyN!TTpJBX}g%qqjU;*yOkV;yeQ7^1jY8>=G)#h@T+9KWp;*o{ZDWK1a<3X&?W&E3@(X9PAuHp)vPNHP04AQCkkBON_~0Tjg2pTK<z38xWL%>I#mha*&$'
        '87>Vmh7lPpFc@x#kZ=}i;2KSZRuUO5RnWr7k=a5OHK=qA*dm09?tnZ&#v-B`zoVW&Hlb;2ZiPn8%KNP^^h9_Ym5dU)np%w0P+68Dg*B{-bOT|ik^zZvg5G7v'
        'IZRTCxWHbF0Yycux-iEqH^>i#O24!~9H0qdK@bB?p~xC5-o7;p%aM0bMGN?W#$rZ^M)%-|iDJldsUvz~@`X}>Cy)aA?&=GBO2aiZ=-paMlzAjd@PO19b(|>_'
        'db9~~fi-9%=-8+cuE)S9q$>0X4VH8GiN>o7@)>q9L0?NFotVhrAR&oCw?d_gv5^9mfFFP_kdcH&9D&{!3QTb>h(dD3YTSS+zzG^@t0lj=x~}0|-%*C|D8t*Q'
        '447P);T%m{@@p6a*fwRx8sGuVMl*&tY;Zkc5Q+ogP=Hor{s+FWqj8)s?Cfx_bOD`7S@g*Or$AETbU_jdeV8#^z+>0Y1zZb*4PBXzg)_I=0(=1o0-X*V%AoP<'
        'IGPs$Kr0M*izQ|>U)VL`Hd{m>0wya4DCR6CqqO3l5e<+;V0#Mca1&(=$`TV8R(L4IVk?L=%iBRwE#;#rLr5MV6CQrED5xPaPyz6A#Z{a#5KJe*6#zC6haJfo'
        ')FL8^;w5P8*#h_k7&>M(3JQ#m#ux*K7!4*5zR2&8Fi^l+Bnt|khKF`hkjyzyxMtj9Z=tP-69yY-H9}=TXT>;14om~U6k3m#2K>#&34;Zt#3t}0XK^?$LJ@`s'
        'l|Wwb_*i<0dj!}K59m|LIAH*Dq~U=|csLM$bbxf{$QTirxl-bO>noUPK?)Rxgo#oH3y>CYIj#d*$2fykAj5#Q28%f#%NZD4VmW{$_+}K0gERo?qH<{1<I(~Z'
        'az{u32)RI_QjI4K0mGtCAl@)lMyVtXtigs>V*$BUj5091G=U>91@ExJh(XN|6s->SQyU`;P#;|iL9#@MC{9KuS*{d;1&Zpigdsc*0g2Y=LdI$nCk)`}Mu;$F'
        'EY&<p7=TEuKo5i~L#>Y`43aPM#IVrLqkLiUILv~MU>ew17XU2bAT4MDA(VpOmM{!XEY9Y2Uv<4}`}7oloAzQG#7zZG77N00#YTzk!PDlv1AYpHC6Q6#q1IO6'
        'aG-SV+Y=v7U;1|Lw^z=5*SV7*WAfnW(Z`2RK0JK%;PCzA(b1EK$<dFJ$4`!aa`@os;RnfwPk#8pj}IR`O}_tw<nf13kA6DYN~wC^x^O5K4p8U{a;-bbRV(P5'
        'tT3VLN^LP(lpGA7w`>Hv$q4qwP#}3EN;g0RR2=_5Sz&K7g1^a#*b(O2w?W)wgZTDmlex(T`R$JbT^%vK7&I>*&b&7()cTCIug-j0S7%k9b{<L=;VR(j=CC!K'
        '2D`<lY;^)&H<_!`W`<i`UG*2~tZmL0hLx`F{OWXgJ`JLm$F>@%3vD+5LK&X?ESEr`s#s`*RVzPFX0GclJ85#}o~Nzvs$#x?HtYa+UIIG=$cU*&wBO%6s9K&5'
        'r*2xLtF!rZ)a~I|I`y;aq;<2?^t@{7wTjzk2ZL`Cv~b$lY~K6gh8&p8rxh|N_^a^e)k0`mRPJQjbbXbl&9q(}aszM#83fqcVB8HX%bVFEPae|!{fBZdd1#Wu'
        'dF|UISXxcz&Ady_n!?xLOZ@X$UFB6@UnH%cxvKR=QdUsG@2|f(kOWf?l1ELlQSH5j^Y#~Cdk8|izID~KPbwtu6gD1Af+{aIUwv3zPlFF?zc2}bAB3}-!Z&Gm'
        '>M-bn=01}qcWAhI3B2Y_p-Z1R?YSv!mdTO}q63WQGE)>BL)*+#Zo=#j=sH_x{G|8K2Vxn?ge_>Hvl2aoaqe=U5|L*V@)ZyY;6Y)D6{T_{SFUv78NbgxgqNQ2'
        'jo7ZKQKkdQg8R~few77RnYW(n%t>83M~WN*bMz}wc$e`&WT+`5DLof1)07opr)DF$MbQ0c1Ia{{D2SX9XBf>L2m&v%Qn8XD=0Hh|LU1kw%Ya)rlcF@z)57}P'
        'mA1(IMskjbZ{=<q);It7<?FwG{hxn+{pwG@I6i*;@87@v>Nl@`_xG27{?+mE%YXgh<(I#G_2sX>`QzV?j~@e~DJ=QwFE79NVtL!~F_G!Y8|wr*m|fh7OLjZ#'
        '#1(GV?>OBTrDUboh2mLR=307$OlYJ;W^xck0#Es@%m^zmEkq9dryRf~DJ+DUZ8%q5D9ulO{^`yZxqy6G5^r*-mxTiXWS}o76B=~Dp=T9dfF2+_9r478Tq0jN'
        '$SyD})7wP6u7PeATxy{BXo^Hw^v~+&%RbPwXjrbk2#vr$_xXI)a)wQ?oY!?4(mqGGZ80&@Wl9BWhM|6Mr!JRE4?gME--5bSxWO@LwCVcV&G6~KDtf@dHaH2L'
        'oEbwmk31$P^R~&VbkTd3G8bRZc{Z%p!LDa+Hmjy5DU_?qYP0jAx4iofe*Oz`5@B-'
    ),
    'solutions/I007/007_007_medium_04.json': (
        'c-rk+U2h~u6@8DC|InIe+o|u501s$mRv^}1Ijg+jRjazY+U}%1J(})uY@$2>ibNzpNWAhuh!8JGh-ZZOGi-K$2B&(yJ+*7MWCvD?W!W>+)wk;2d+x1sy5_TY'
        '-${~D+qrJmj^0m3rFU(W)jqA8+|_B@)U&Q?#-qJ{T$6q5^RBw|>7}b@9yjch141~FRuF3mXNFp$^n7&Y+b+$T*|@;K@vN@rAD_9&*898}chjcEXFm(?ljXl8'
        'p$BAd`I>CJ#^>{w&-ZTJabwix-HSWIzxi#WHuqyUts3~+w!U32VCj@3hBC^y#jlckTNgDxlU7SBiQsy}>a=P<NxSo@Z_k^$*a%U?+I+CT%6+>r{o0AevKN*g'
        'edJDVvG?KehcunQt-8C$(50n5!J8hg0`}SRMOch?8(EnDY`xiz>2Abt#CrboeD4kRcJHS5Y%e;)mc8|xP1B?5!kyg`4f5d8`1b8>L}U5#^S%2-3*nq8MhO5+'
        '4L~e+hftv?<w{f4qukm%d%S;#33gZ2-=zhigkoZ*4JCTelsgNKxP8O^gMl)v2Wv1)P$86|oT|ujm@-6hsVvpTD9u?cBveqzsAZB_$|Sno5aiuu2C6BuRv1kb'
        'RosXO7KoKXXr`6bMk__xFf8o2aEBQp3uR1kYZRO@Mi{F3L)Hvo!U(i<rl^gDgj!?Zi7~(%GektPYlxPLC<(_ECsYm!8sm%@!KskKNUe5}O2Q?EEsy~B)<mm`'
        'Gim^I0U)9hhm{k<<|;MT&fzBr1&bt2DkN4a33LaX?FPYGOVI$rRV5Ipdn_+%bszvj35&8;G=^-0#GnZYh9q$*V?%_+>WokX=>};s!&;8gS{cIyVIkMC3AjX4'
        'BAQBLDHSA!Ym5*mKFKxGr4Yt}Z4br6s1lk}t)+=hz_B{3U>sQ5DZem8E2<?$0ZPp|qV=GqMUfPSe#4msgd&v#3QM>UNLfHPH@iawE{Eb0+`t}om|@sffDbWT'
        'hXPhc$Er&U$q-T|Y!o&KCkm7>gdVMESZN6q6&D7r1r7)s=^Ydmjp{XM-JtYJ>PTg2j@=B2Q>ZZ|?y<5oL!U-(u~;KIaU?;Znvpq8sgmdpBnCQaIZ_NBfE^|5'
        'ghRG13Pgvlg5JUe!Vtx@#9mJOEen{AmL9~A;(&7x`+-Gev<9pQ5TfBqtZW6+9-^-SVuG0>L#z!r4h4=)#29mHRlP=0eJ2pU6A0hBKv1DI;@5%+5gro=8cj+X'
        '1#W;XXsA4Rqxsj$1IT@j#>^P_lu`q0dTYH=b+B#zVdViRImoc$AidJW_BgN>*%K6~8i|mZxI93IQ&v(&5KA>o9o%68&}<oY8jkH6eP6_O1FNtVa2xoC4P<es'
        'I@tE$4im)10h%#LbKniwmc;{$1Mo?WxEQ|6E5m9C5g^`R4<KHOaUGKfT!bA8Zkw=Cnt}2_1W%zW453`|xIi!@JQ`C{>ZqUs;2A7oqYES*upcN8g04_OkAW<3'
        'qoV>LNMH-T2L_7aGO7>^2mMCKz?A7dRv4I>)mR|3zOp=yZm=xO4S-o5s0NRX!R`(c00Uq|Rt^*h3It9`VJ+_i7F7t6$UwJ3ED<LWXYdem+5k-8`Nj-Y2-Y%q'
        '2bBhqZQ~PwjB*|n3UmOARhX8zW`mr?UpV!!5`jSxF$>({PprTKtpY_i&{bgKO2#At<OB3OWL?PqP=!DNX-c3EFvsg8f<nm91UMvQRDX)lA*e#%<P0QO4pa%K'
        'ZZL542MzHY*&xt5kS{0*G#Mz!NN<Kpkf96|1fqplx=)oL00a~m>Yt$nL{)<5<xzN0F92;3RS5tjdOv}h6L4jiO3>k?!=imyXaN?-H5h!@-U3@^CMFXQLI4Fj'
        'hQS}hhSru9XdP%0KnoN}tiZz~h|v77D=>+zEVc-X9Tv?ZG;|@Tw0Bhs8z&PNv%0I=&P}`Y9RHi?^*W2I3LNzV!l}e+5$gk`^|=NEB|tVnm-yBb!EjD=>8EEt'
        'oT+rvnO|SI@NMhPf{oFm<D-ubPaYp0Jvw|pIXXUhk{tgid3tjElfy^P4nIg9pZxHHA0Hk)OTPbu<muyQ$3GpdtyG<#x^UPP&PnKkZ!J5?t{3zz@Iv3_1bed+'
        '(APi?pkcsD_5Ugr>NYR<+W;tjn-}7ZUc^pV{|^Br-y$bA8ki5~*{cC^@l0pbRTn<3tBa~jTaPss;VN40>RdIP^Sb_1wm96bo6OZ|Gr_H{uDa`VGHot<ze-oP'
        'esSzO8wb<<2`wdoeS(F96HB|~sUs|?D*6>+)FRHKiEG=NF&bUCt90tys+jfkh8-|QC9@U+H*7sb`~B4xIX?(a-MB~>$L{H%+rtrb>L=CN)J@LQ%c`lDOI$xV'
        '*!Y&f6hXU~%sO90F<|7fiH>ID3J41ED*R>D8%>MKosFBetMarN*NgLP8Xih266mN2Pp?;w<;|o=$rHN2|3vO3PfT(+tNk<yj#lGYGi#HJrttOm5`Q(RtGw#!'
        '>tyODuA2HHDJ!hN?=Qa-kOWT;lA|VBt?a!%cKiJo8iLWbo4RV;B^97MhKmQIu$0eNUusxfPeTZ5-+P3-Z)CF?BQ$Ay?wC|z<<_x`WYoB<$i2-nCtc2&Ejgi?'
        'Wu9e<7MvD^f*1u~7rdm}IY_-+l!~ZwiT6?GuQtpwk_lVTLT9CxhH>t45Id1)RF@vToq^64;4(1cNUmJz7^TYR-cw$B##d(Brbdx&SQgxumQq?4TxH&RuCZoa'
        'I!B5e26G9*UwD`CAWEqzBq==?E(5hL2=KMCJVnm^ryG{x4X~0k;tZp?BOtm(Rw`BoRtLhuC=BO9u#8Iqf-6cRJuR%yU1^KVuPo=t_}cEeUw!kBU%vY5*Z=wF'
        '*DwF{i__Cr|Ni}}uYU9LcYlBJ=U<(kzWCQ4UVQo6mtX$+n?L^T^z><vk{I&UUtWCi#r(F@QzFwvG?oB5m|WjWNVXg7$Q5qVZ3W#IrDUbofI(K4xt1O&6B^*i'
        'OfC&{0sPO(jIbi8<D3Yp9EYYUER30TIu}hS&Ch-Q$<`FWlh?8&-sD(brWoU;&3qA_DL^SYf^2vYPWYxB@x+N-dT*fSL3BaQ*Fbz-|6C2Y(LeFg7(nRTXZ7=W'
        '8)&BJSFXMeeZXJ&e75K~n?10c)pZ(RpQG7Mv0tQfNCj^;Q~lmnUCxIdeB3U-;B=#KLtxTq&-JyN;L{DS=mDot69k<Tl3lMK%8$-w(<ZCZzW2;+_Fu$#zFDms'
        'vtGE#q#B>4SX@<BtC{=W^6oqM{V!?OS?v'
    ),
    'solutions/I008/008_008_small_01.json': (
        'c-qZaOK%)S5WYvse;Dm~z3KNOzyUcX0%1FHqFh*O)YH?m?qqgmG!J7F<p3xWkpLla<v@rK7bL_PA^r?b@-wKJea+fV;)q0vWqEgcy1%Zks`{&H-@AM%2nJPc'
        '>ZTf84F-ubm5)*vrnxm~SmkL``#c*AyLowZ$JyE+y717Xje`Yfgb+iD3c?A~iX+bXY;NSLI*jrri(y*Ur0HyUVv4nAn`d>Ir!e+e`y4Dj0)W;^1E5k2Bg!}?'
        '!?jluW3Dk*OfxKIZ}!`d{TXm&U1mz31Cy$9)oO#8$$}svnNWl>L~(Cj>8rb8eNejUAW!2Z#r65UsqV<SY8}3Zwt3s^y%6K(?oAvPU}{<)&nF@R#H3VMU;$nw'
        'nhuvy>JwRd>fYi@Ym+lQXU=}s9)bXm&~SZZZu8=2fB1sc=*((-YW3=&4>a&oGkJ++=rvo0o^RRW>;2*D^deFWaS5qOu~G!0cVXi<&RhK^9W4c8LU1JslZ>9('
        'tF;F+t`(zNYDA^h?A6$uS$)n9Ofk-}P(WQHfth?`;R4CfR4ODvPPo<xtFzI=l2A+)lM+b^YW8Y$1;~()TrfDfh_K<={UwEC&%o_U;#27VCzO~oq%qM<bHceq'
        '>KsQCrK!f?XD%oqM7$a|z($H_#3*D6=n^|;2Mrku^t8fSAc@3FBY9S`r%hUWP`R=W58yK|k5}B6;U07oTB%$bv8qewR3xIL6sxIFZw_5Kajmk~W#d+FrXb^H'
        '(n1V2cXw`Y?Oos6+1$Ds?CkDs2fH5yH}-Zv+1k9dbuGBQ_u;jVw{~s??|%^7xPEK*)4>YG*RC{e$!vvseqa_!dzJ&f7zd#xdrK7P%P5cwQ4noedsivYi$wvd'
        '_B%^~U5o-q&%4TiUyQ-B!F+oZdWz-RK6p7n=-FuPr_ezAsjtJzfr)Xq8jircWf-*WrRhe=yem%g2-@wufTbq&^>J8~`C&&ZF=^%I{brN3&@-=KMv;U{rWJyc'
        'h4H+f1cQ9sSp?JOULF(%THsSY8cfYm2wkp^o341`5r(owD3mVnHRgi54ZIM}S??K|EDq-ld-zJr+cr3Kg`bqBI0z4Yo-RyWHEq4yMG0P;7ESHq7iYkr$vmV_'
        '>#x`y`VKRUy_sZrReKxeSvqg3F?2afQVF#k{vy5PW%Hs-l5M=PvCW6UwhFeI)RjTY(`QZIRKYZlUHV?&j*8S<U#G`G=?ddZ7YB(43*5%yvJtdIN5M`WEG@gz'
        'xo)Go3ALbAT^gU&frre^fZ=G+nsR@68=AilTMwkJV+3*U1=DBXnXo!Agp1bl2t|}KoWx1uBCaDEF_(};ac8xO7_vyX7{@fWv6IMRtVtw!%n}UaHi{SNKB(PM'
        '50;>aX;>$tL~^*YP-Ef#!fb?P;sgX4devAX%@Sdd6(%tR1EO^f)5H<FgoQgKoY5XKqb|{qut`is<g}wQGF&Fcpx6SSg%+5_&P0$)2>P^`qr_2WB8f?ilu%3L'
        '5@PN??;#_RAVe)eMiFcc^qn-05<wE835FU<FaTS|NJKfKgtOL5IM&XZM8}a^B3p>~3U?(|PyYPs*>8{k{p<15pT8WBpZ)X0vq#@P{r-=WU%noXPyYV#<l%Qu'
        'AAa-Xr{Blp8*QrvQy%?#^5DU2*?5e2IQPaPfkwsgYjMfCx(-Ziih9lIE>1W}oQwsHlEg~xAY@EN0!PYnsL$Xj7bOuQF<h#dMbOO}N+gOkfT>kD=OPr^18489'
        'ZDASU^8`6%!MsR-8YDV`+=H`61Y`+B!@)@gZqgu!471!hMJ1LJ0wh<7_&ohwPB^8XFqA<ebn@xHn8`q1f?S#OxYYr7<ZLq+oW2AmO`3*n+FKCY63Rt5OR1Jk'
        'Kh#&&&gE?C=uWlxzsRYB+d3vZS8`oy3K;FN!Xr2}Amq61j}Tls7E>opnMXeCq-O@%-Te3ahqbrq)D(r!CL!476TjTJla|Yu;P*eZ-cNe'
    ),
    'solutions/I009/009_009_small_02.json': (
        'c-q}qOK%)S5WYvse;DoAcKZDYa6pcUK-i9)C>LyvdU|T?PG)yj^Ds714uB#N2@n!j4ulACK|-7n;?LkDKZBat*R1WtSV|7b$kxuxc2(E+RrS}^`{3%8C>m6?'
        'tD9<YJsM=-s*vOm=Y@B9Torj!hhj8X>BbewJ@9ong!s_q4WI#8BZLU0sIXQWqAB6lsLALAsya@JW|ZQ<QIqGB*ZXd~^z4gKT^2dM`>cJAW*<>R*T_omesa6l'
        'e(X(5D-R=Ah61ClDySAN&JU|+S%&I<TpyHB9Ta(b0g!Gm9C@ggr|9`xzw34`@N#?mHjT#^a9$rzhOW%X@5ere|6q30h5)X|(BxWrSY~T-kr`)`Yj5Qh*5r&e'
        'J!QRk=sOyOq1(S8GV+=uBQK9^cKdMUb+SmPwUQA@jTTy3&D8&ne)U}QH%T=kMjD)qX{m5tYR<tUxfPT%MzxgMip%8UwC&1Syo?e}a1mHZG?&u6v1E}oiwL=8'
        '1hEoBEk6e<w^kTox#F5y4C`{KLu;mlP)rkUn3XH%Mu02bC_)9-?DZuQSyrsgpyoKYP-n3r&xlAWqqU?;OMaO|w#HOw#?e+%BJ??#6jW;}jldGde<Cl;<XMd#'
        'HhCRT<H|Zdz|W#QULc>Rd(aJNRdF7~VzYU*u6AQ_4>^Q#A6g}^%LW$T3{kY*e(PhfzP)vKW9R0^*80ZvXlr|CGur+ry0x?Y$;SGfjT_O;oeyt(ys>pBdjEsy'
        '*3CQHpAHsYLJg&BH^Nq@r)zaqwP!)lw*UmY2n2f<K=5|~gm@P~$hQbYPraaRbms%aWG@}mVTc`a7=}8o07FdMFS#P~p04dIUH6tvo8G)gu%9l*XzKD%AIIae'
        'IP73$F0WwPXf~tP^^_Nd`&D}(JrebQQp*DjD5PCPIBd%EVC=B}J;l*r=#FA+a6{U38!26*lrY8#!`%!eUrAV{GpZ+DXzWI5JnhHhOPRO*Zw%wGU%K%@d>D#+'
        '7UH6P>m46TWNkQZYB;a;CYBj9EBZk*3RprdV<{Yl&TE_ow?8VXI{3I4<;OE0mK#egwk1>>+!*Z~n=i&)p={FC)lIn)ZJKDK$)Su|tYOp?O%)A`6!P~XI2z}{'
        'hdMuwN*KFPLK<ZOV}RA!X(MXEu0>l#G>`3CN8f69*lC?sb?L&WjsjNi2vM#L+E5<O4?NTF<CcXSI!u`RUP8kN*@>$I$E0c_w><NlC%8O-aF%9-fdOU!Qs+4c'
        'a6)KEEhIimgkvU6d`eW3FloF^vUFDRgBp%{ZW&30O=+r=OiRN!cV00fd_r{w3KK1eOp!^EDM!3=nPZeH@Box&!1&xP9u#q%_B;y?nWdCwDOU+t;5u<qXU>t-'
        'qeI`ejw!eV>j|3+lS+~S7cSA1rNk&R_grGu;q#tnqB3mDJR{C9>K);lr%9$*#w^3^3r5kg7lI{R3eKd+j0B3@c$e8Ufw^ao8DIEaNY=AIzk2c8(|`YZ`uyiF'
        'cXwa>^TUfL-#-8TkCR`%-rYU<`^S^V-#vf)&9k3=-`%~1Es??@Pkudl^k`zXyGvv|Wn)%AYvbeBLdmkm4qWQS^%CijW|C!~Q^k`k^I8I?Oz1?>#CVAvDl!F0'
        'mJpU&Duu`XPC1UPZEDe(S)_9+M6o{re}8ETFVMft2pEsyB?=WGvk9b>VJoSyN-!HBh(T=H5g<-@31G1I)*2I}7lrsT4V@1-rJ?w0goV&aX!v3x1VxFG<?`cJ'
        '3E&8PGZme_3}#K9$8Fhr6x<TGjCfK~Et-C+uPv?1$<VcX)$GTQQwz5xCO%hoA$MbZ+e3xNyY~1YIyt9Ys<~|LH)WB8xYM4A&+dnSz5Z(L%{p}BaTx8#7+lE0'
        'eCAGDu3o{v{{Z<`O1S'
    ),
    'solutions/I010/010_010_small_03.json': (
        'c-qxiO>f*p7``L*KUh9*w)5?o0tb|a3Ph4Bt$JZ2YwQ_sruD8Ze}sgp2SAmm1PF;M2TFywAR*2O@n=ZepTTQ;*XvEvlt`&WH`&-8zw`KcKm5!)d3fy|&-2Sl'
        'S9R&%@chK;(nYBa(=66$SY~Nmxoqx_TDvT|Z{x}x+VD`PwS@_2j1VRqDXao6u@Z>T&Ni}T6-HS-H()le)3h6&>U`}w&gNB-r7-qsbL}k;o`=V1G&t{0_nX6h'
        'H?@rITo*0_u4QS<6~uX@2J;G6J_xIW!j=bFYA$r5HMK{vE!W`(Xq)%+-h~)<cJJUY2dZgx+!>DgpbuI1jz3(UGz6?3#HRbKU988c`=DjCy3hXTg4yWIY<z0='
        '>S74wyP2N8h8enIX6V(-mZy(KR~bcwnNpl1A_FEVWm5cS_8aF;f0Loc1S>=t6`Vs6Vy;GK8DT;xA~+yY3Wga|m-6S#>~o#~cND@BzFbJk#T!c)8Y`umN1#Ap'
        '3eQvL<c}Z;KO6{Qh8V`d<?=@*g2cfe3`mF(K03>R2*entsxejk>e5LBAq-O{IKxVkg_^7rBn)w)1g97&A&8`xa*t5SC}|2*VL|0N*~9^&SP)7AA*2wDyf&L>'
        'ReDyZl>@CSs_+1gS#iAby-&H{8Z_$IlUOY_7pZG&32VrqEvB~7@~Wuq>dp*=TTdGVe{*-|-qzl&t)0!S8{W?D-nO^<p?7<4_v5Y2yIVKCTYDee{Ag?EuJ_*i'
        '-tAj=cR%r0D6X=FZkEADtru_XvTo11fdBU{kk`3D-hLP8+wTH<`(5B~jSB<CvQ2Z_8!*|8R&EAev75OnEG<wp%}pv$-_JE2rEW*bqSZ~a2zux&hp9Ss)p3{?'
        '*<tHeqSMkYTFiRhKzC7rcwmBHVUq}{fQYUHd?4gZ%LvRCQTB5UUGJ$F`7?bKLSySp-7cVPOsRk+P)Ma1fo0Hc^y_5TfQEW*!bKAvUS@XF_l7oi(?aJ5;i1dY'
        'CBaqWHrOx}5VKicSJqsdf4`nPD4r%-#vZyBGc-<5=UG{~ILzkhqKn2%at7-jf)y+X0HpUT&hoZKw(-WsHXnK0(%Y(2TX>D1ZeC|~>CG}@(|0|4l&3CsReJ0d'
        'HrKAO#!DPfup7(mh1YmG_I5I_r*^#!-A22+X+X=W&~9FN4hnY;E{^?%%A<aVv$!8NAxLfO5~O{QOE-tmgyn%ITr|w34QRwD(neb*jS3hyRz`t}BN&m;&O{mo'
        'mLvfz%8D9gINX7dQWC{1NS4*^SN3QCOHjm=!6t|jh&yz1Iu-=6IKn|<1rtp_VH8p<5gNrpCz@a^Y-}y2i6yj$g?%Bsq61_`ZK5#7iJ>C0%F-axJV>-gCI-Nm'
        '2Z|Z1Bib}lSQ?HJOPP+K+)YzpJ#qm_x1SA=kw~BsiwV+_;8-IXP!lDBBt${O8!&<aIA)AQltVkiSt7Z`M%h>=%0#wDjv?bK+?7^6|KrP-zdrlt&u1@w`eHJ9'
        '`S<rPpMLY=yWdZK{%SHg`Rj+1C*Qt!^7Zo{f16BhBg6%mJpJY5@#AjVWP*6Oh{m#j#`*D;gk)V@eW-=JS_`^02`7mSjG$4H!~wUEG8RMvM>6J8Ac&NWk_Zt4'
        '`vDe1A1gF8bI2$FldE(tG$@P@Z2VyD5itXNo**k@pcg?;N)r`XC^ZK11XTjrunbA?Ezrm!&0=n?qyY{BNKmjU#8=5@Z*WRJVQ3D8(5k2VywicK0J+lXaU%rw'
        '$j0?TafS+*)M*+vWgmmq7O+}`T}d_G3{!o5?Y-<w$M?(S|2j^+xJ_Wfa~0R7I)~ALS9lB>E<xFv4GI>h-}d>_y2v6Iw%XHSw)_A6;oCZR>P+Xkn@>X^=MvXH'
        'xz(0y@4)ZBWBWyO'
    ),
}

_COMPONENTS = {
    'generator.py': _define_generator,
    '_shared/policy_suite.py': _define__shared_policy_suite,
    '_shared/source_paths.py': _define__shared_source_paths,
    'solver_code/solver_repaired.py': _define_solver_code_solver_repaired,
}

if __name__ == '__main__':
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
