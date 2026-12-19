#!/usr/bin/env python3
"""P0115: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0115'
_SOURCE_MANIFEST = {'id': 'P0115', 'solver': 'solver_code/solver_repaired.py'}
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
    global Path, __doc__, generate, itertools, math, problem_id, problem_root, solver_path, suite, sys
    from pathlib import Path
    import sys
    pass
    from source_paths import problem_root, problem_id, solver_path
    __doc__ = """Fixed 12-hour, 109-state, 216-action pricing MDP. Scale is transition support per state/action."""
    from pathlib import Path
    import sys,itertools,math
    from policy_suite import suite

    def generate(n,r):
        if not 1<=n<=9:raise ValueError('successors per nonterminal-to-nonterminal transition must be in 1..9')
        actions=[{'price_per_km':list(p),'wage_per_km':list(w)} for p in itertools.product((2.4,2.8,3.3),repeat=3) for w in itertools.product((1.3,1.65),repeat=3)]
        cells=list(itertools.product(range(3),repeat=2)); base=[r.uniform(24,42) for _ in range(3)]
        dist=[r.uniform(2.5,5.8) for _ in range(3)];elastic=[r.uniform(.52,.91) for _ in range(3)]
        states=[];tab={};mid=next(i for i,a in enumerate(actions) if a['price_per_km']==[2.8]*3 and a['wage_per_km']==[1.65]*3)
        witness={f'{h}_{d}_{s}':mid for h in range(12) for d,s in cells}
        for h in range(12):
            for d,s in cells:
                sid=f'{h}_{d}_{s}';demand=[round(a*(.7+.35*d)*(.9+.23*math.sin((h+j)*.54))) for j,a in enumerate(base)]
                capacity=[round(a*(.57+.28*s)) for a in base]
                states.append(dict(id=sid,time=h,open_requests=demand,vacant=capacity,occupied=[round(a*1.7)-c for a,c in zip(base,capacity)],previous_demand=demand.copy()))
                rows=[]
                for a in actions:
                    price=a['price_per_km'];wage=a['wage_per_km']
                    served=[min(request*math.exp(-el*(pr-2.4)),cap*(.82+.60*(wa-1.3))) for request,el,pr,cap,wa in zip(demand,elastic,price,capacity,wage)]
                    revenue=sum(q*z*(p-w) for q,z,p,w in zip(served,dist,price,wage))
                    if h==11:nexts=[{'state':'terminal','probability':1.}]
                    else:
                        demand_center=max(0,min(2,.75*d+.4*(sum(price)/3-2.4)+.2*math.sin(h)))
                        supply_center=max(0,min(2,.65*s+1.9*(sum(wage)/3-1.3)+.15*math.cos(h)))
                        top=sorted(((math.exp(-((i-demand_center)**2+(j-supply_center)**2)),i,j) for i,j in cells),reverse=True)[:n]
                        mass=sum(w for w,i,j in top);nexts=[{'state':f'{h+1}_{i}_{j}','probability':w/mass} for w,i,j in top]
                    rows.append({'reward':revenue,'expected_served':served,'next':nexts})
                tab[sid]=rows
        states.append({'id':'terminal','time':12})
        masses=[r.uniform(.3,1) for _ in cells]
        initial={f'0_{d}_{s}':w/sum(masses) for (d,s),w in zip(cells,masses)}
        md=dict(states=states,actions=actions,transition_reward=tab,initial_distribution=initial,gamma=.97,horizon_hours=12)
        V={'terminal':0.}
        for state in reversed(states[:-1]):
            sid=state['id'];row=tab[sid][mid];V[sid]=row['reward']+.97*sum(c['probability']*V[c['state']] for c in row['next'])
        return {'model_data':md}, {'deterministic_action_index':mid,'value_function':V}, {'scale_metric':'positive next-state support per state/action in the first 11 hours','positive_successors_per_row':n,'positive_transition_count':99*216*n+9*216,'illegal_policy_probe_action_index':216,'witness_policy_simplex_mass':1}
    if __name__=='__main__':suite(__file__,dict(small=1,medium=4,large=9),generate)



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
        ap.add_argument("--seed", type=int, default=int(pid[1:])*1000+1)
        ap.add_argument("--out", type=Path)
        ap.add_argument("--source", type=Path, default=here)
        ap.add_argument('--reserve-blocks',type=int,help='Enable the coupled citywide premium-driver reserve and set its maximum')
        ap.add_argument('--reserve-trips',type=int,help='Maximum individual premium driver trips shared by the three regions')
        ap.add_argument('--time-limit',type=float,default=3600)
        a = ap.parse_args()
        if not 0<a.time_limit<=3600 or (a.reserve_blocks is not None and not 1<=a.reserve_blocks<=400):ap.error('Invalid reserve or time limit')
        if a.reserve_trips is not None and (a.reserve_blocks is not None or not 1<=a.reserve_trips<=400):ap.error('Use one reserve size in 1..400')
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
            deadline=__import__('time').monotonic()+a.time_limit
            rng=random.Random(a.seed+idx)
            data, witness, audit = generate(n, rng)
            metadata = data.get('metadata', {})
            if pid in ('P0169','P0179','P0208'):
                metadata['source_variable_count_band'] = metadata['size']
                metadata['size'] = scale
            generation_notes = metadata.pop('generation_validation', {})
            metadata.pop('feasible_witness', None)
            if pid == 'P0179':
                metadata['modeling_assumptions'] = generation_notes['assumptions']
            if scale=='large' or a.reserve_blocks is not None or a.reserve_trips is not None:
                import rideshare_budget
                if a.reserve_blocks is not None:
                    rideshare_budget.add_shared_reserve(data,rng,a.reserve_blocks)
                    sol=rideshare_budget.solve_market(data,max(.01,deadline-__import__('time').monotonic()))
                else:
                    import rideshare_continuation
                    trips=a.reserve_trips if a.reserve_trips is not None else 348
                    rideshare_budget.add_shared_reserve(data,rng,trips)
                    reserve=data['shared_premium_reserve']
                    reserve['trips_per_block']=1
                    reserve['accounting']='individual-premium-trip-v2'
                    reserve['coupling']='Premium driver bookings in all three regions draw from the same daily reserve of individual trips. The unused citywide balance carries to the next hour, and its opening amount is observed before quoting fares.'
                    sol=rideshare_continuation.solve_market_continuations(data,max(.01,deadline-__import__('time').monotonic()))
                audit['model_variant']='coupled_extension'
                audit['original_dimensions']=data['original_dimensions']
                audit['coupling']=data['shared_premium_reserve']['coupling']
                witness={'eligible_zero_reserve_action':0,'source_totals':data['original_dimensions']}
            else:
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
# solver_code/model_constraints.py: complete in-file implementation
# ========================================================================
def _define_solver_code_model_constraints():
    global __doc__, check_solution, itertools, math, time, validate_input
    __doc__ = """Independent finite MDP policy/domain/Bellman verification for current P0115 TeX."""
    import math,itertools,time

    def validate_input(d):
        states={s['id']:s for s in d['states']}; H=d['horizon_hours'];actions=d['actions'];tab=d['transition_reward'];mu=d['initial_distribution']
        assert H==12 and len(states)==109 and len(states)==len(d['states']) and states['terminal']['time']==H
        assert abs(d['gamma']-.97)<1e-12
        expected=set(itertools.product([2.4,2.8,3.3],repeat=3))
        prices_wages={(tuple(a['price_per_km']),tuple(a['wage_per_km'])) for a in actions}
        assert prices_wages==set(itertools.product(expected,itertools.product([1.3,1.65],repeat=3))) and len(actions)==216
        assert set(mu)=={s for s,x in states.items() if x['time']==0}
        assert all(math.isfinite(p) and p>=0 for p in mu.values()) and abs(sum(mu.values())-1)<=1e-10
        assert set(tab)==set(states)-{'terminal'}
        for sid,rows in tab.items():
            assert len(rows)==len(actions)
            for row in rows:
                assert math.isfinite(row['reward']) and row['next']
                assert all(n['state'] in states and math.isfinite(n['probability']) and n['probability']>=0 for n in row['next'])
                assert abs(sum(n['probability'] for n in row['next'])-1)<=1e-10
                assert all(states[n['state']]['time']==states[sid]['time']+1 for n in row['next'])
                if states[sid]['time']==H-1:assert all(n['state']=='terminal' for n in row['next'])
        return states

    def check_solution(d,policy,V,objective,deadline=float('inf')):
        states=validate_input(d);tab=d['transition_reward'];gamma=d['gamma'];tol=1e-7;errors=[];residual=0.;count=0
        def check(ok,label):
            nonlocal count
            count+=1
            if not ok:errors.append(label)
        check(set(policy)==set(tab),'policy defined at every nonterminal state')
        check(set(V)==set(states),'value function defined for every state')
        check(all(math.isfinite(x) for x in V.values()) and math.isfinite(objective),'finite candidate')
        check(abs(V.get('terminal',float('inf')))<=tol,'terminal value zero')
        if errors:return {'passed':False,'errors':errors,'checked':count}
        for sid,rows in tab.items():
            if time.monotonic()>deadline:raise TimeoutError('3600 second instance limit')
            a=policy[sid];valid=isinstance(a,int) and not isinstance(a,bool) and 0<=a<len(rows)
            check(valid,'policy simplex/action domain '+sid)
            if not valid:continue
            qs=[r['reward']+gamma*sum(n['probability']*V[n['state']] for n in r['next']) for r in rows]
            err=abs(V[sid]-qs[a]);residual=max(residual,err);check(err<=tol,'Bellman equality '+sid)
            for q in qs:check(q<=V[sid]+tol,'Bellman optimality inequality '+sid)
        dist=dict(d['initial_distribution']);forward=0.
        for t in range(d['horizon_hours']):
            nd={}
            for sid,prob in dist.items():
                row=tab[sid][policy[sid]];forward+=gamma**t*prob*row['reward']
                for n in row['next']:nd[n['state']]=nd.get(n['state'],0.)+prob*n['probability']
            dist=nd
            check(all(p>=-tol for p in dist.values()) and abs(sum(dist.values())-1)<=tol,'forward probability conservation')
        check(set(dist)=={'terminal'} and abs(dist.get('terminal',0)-1)<=tol,'terminal probability one')
        expected=sum(p*V[s] for s,p in d['initial_distribution'].items())
        check(abs(expected-objective)<=tol and abs(forward-objective)<=tol,'initial value and forward objective')
        return {'passed':not errors,'errors':errors[:40],'checked':count,'max_Bellman_equality_residual':residual,'objective_forward_evaluation':forward,'terminal_probability':dist.get('terminal',0),'scope':'all current TeX policy domains, Bellman equalities, terminal condition, initial objective and optimality inequalities'}


# ========================================================================
# solver_code/solver_repaired.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver_repaired():
    global _ValidationPath, _validation, _validation_import, _validation_spec, a, argparse, json, math, o, pathlib
    global r, solve, time
    import json,pathlib,argparse,time,math

    # Every coded constraint is checked; the accompanying review maps the complete TeX.
    from pathlib import Path as _ValidationPath
    import importlib.util as _validation_import
    _validation_spec=_inline_spec(__name__+'_model_constraints',_ValidationPath(__file__).with_name('model_constraints.py'))
    _validation=_validation_import.module_from_spec(_validation_spec)
    _validation_spec.loader.exec_module(_validation)

    def solve(data):
        deadline=time.monotonic()+3600
        _validation.validate_input(data['model_data'])
        start=time.time();d=data['model_data'];states=d['states'];tab=d['transition_reward'];gamma=d['gamma'];V={'terminal':0.};policy={};residual=0.;prob_error=0.
        assert 0<=gamma<=1 and abs(sum(d['initial_distribution'].values())-1)<1e-10
        for s in sorted(states,key=lambda x:-x['time']):
            if time.monotonic()>deadline:raise TimeoutError('3600 second instance limit')
            sid=s['id']
            if sid=='terminal':continue
            values=[]
            for row in tab[sid]:
                prob_error=max(prob_error,abs(sum(v['probability'] for v in row['next'])-1))
                assert all(v['probability']>=0 for v in row['next'])
                values.append(row['reward']+gamma*sum(v['probability']*V[v['state']] for v in row['next']))
            policy[sid]=max(range(len(values)),key=values.__getitem__);V[sid]=values[policy[sid]]
        objective=sum(p*V[s] for s,p in d['initial_distribution'].items());dist=dict(d['initial_distribution']);forward=0.;served=[0.,0.,0.]
        for t in range(d['horizon_hours']):
            nd={}
            for s,p in dist.items():
                row=tab[s][policy[s]];forward+=gamma**t*p*row['reward']
                for i,q in enumerate(row['expected_served']):served[i]+=p*q
                for n in row['next']:nd[n['state']]=nd.get(n['state'],0)+p*n['probability']
            dist=nd
        for sid in policy:
            for row in tab[sid]:
                q=row['reward']+gamma*sum(n['probability']*V[n['state']] for n in row['next']);residual=max(residual,q-V[sid])
        validation=_validation.check_solution(d,policy,V,objective,deadline)
        return {'status':'optimal' if validation['passed'] else 'validation_failed','objective_value':objective,'best_bound':objective,'mip_gap':0,'runtime_seconds':time.time()-start,'policy_action_index':policy,'value_function':V,'expected_served_by_grid':served,'validation':validation,'optimality_scope':'Exact optimum of supplied finite MDP with clock included in state.'}
    if __name__=='__main__':
        a=argparse.ArgumentParser();a.add_argument('--instance',required=True);a.add_argument('--output',required=True);a.add_argument('--time-limit',type=float,default=3600);o=a.parse_args();r=solve(json.loads(pathlib.Path(o.instance).read_text('utf-8-sig')));pathlib.Path(o.output).write_text(json.dumps(r,ensure_ascii=False,indent=2,allow_nan=False),encoding='utf-8')



# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'solutions/I001/04_sample_instance.json': (
        'c-pO5$*v?v72R9%Ka}3OmBhVqV`7P5iR1+fBtI*aLu5PcdR0XY?QSeDfDMR2NNf=TykLVstP$`to<4&UHDu<CD9i#{mbx7kapS}t&ONv4<G0^htsV}?=6E_h'
        'd~@}%-5tlLX8rKuyuNKeh~05~73){c`V_H&9BEwzOJYoLY?Zt0Y~$frx7*XE|C&ut<F0<$?65;!7WStNu8Z{{cH2##0H}%#8%^39VRD9pzHHrX*JJmlZUASy'
        'smDzpUt{~n=`(yvRI6H@ujUuaHM+CLSo3zVM0bwTouhO<N=_}-_|93rbC$1X=QVW)vbqCVT_Fd*SfV>e>CREQb1mOF%XiKeki&#nFPG?<Kf@I+Esjxn>;iUv'
        'Q@BE18shR;fiqlT&X#<M(ibTG6{VUNs60i*sT`y)LHY^gv!&<fTp4^<fOI)XSH|5Ho^%CBSAuk<CtU&3mY%c)NSlMSB}iL<v;|08g0!V4Z2{6uAk}h-icQZz'
        'nljv`2)DVF56>%H9^>q7robpAMkz2#j!{ZSN`X-dj8Yc36d0wzsLPDhSB&#9UC^g4LF$r;bP;Y{qSR$h>Y}>2%t<aulMBw|D^6BnxkS0Cf-w0C^w~i!50(Uf'
        'MY=dRcO<=B${JFMluD%cx>1RgN~CvM(XA7Ouv|HxGs~4{*{RA3y0swhmMhsQE>B&PGb~pwK1mCoTm-;bfz-okb5;P0-hYhyr*Q+#lGKBGQ78h%y3!`he@cO1'
        'MOPdQ)Cx352y6?zK=`y;*jO~<Nk4quMYs5Qu5|cMThc{LA;5|^P7I7WC#Bf<x{LU~UvzOU8!?rL)y69CtP@=*6K3lwaY1<xL~II~qB(G7Jw7I*1C01WwP-J{'
        'B5WWExH51dVwi)f0(m^wu&3uhE`HP6;T}h9O|aSqWeSNST1f@Rc&(gs!RSKpuvWTq#^MSkMg>#IA1!1m<F$7Zv?nRFkeGlCgjbVg<Gkd`NCytE;FN;s4aAb`'
        'Bmut41jR@;g}kF&HX$muVrv6w=RFz8RTTWJA(Deq+Nuyl7oy4_o|Se8zhx$wV}H|FmMEEkQ=!eZwkDTc=_t}i893Z}OD-2+K<O%#A|8TrNTFPgSwW5l=N&`B'
        'JEJ&PXGSFD7G?y*KWK5eR<n%!v_2pdaAuHPxgiUD1us|&kFoQVD>-AyBNi|dya=m8*I9$C3I@p_=?R>xJf|(Z;0>5kQbc_&`iw)q1o%%vLP2v{-ZUVNQH3<H'
        'h_$ymaG?m5M-^I8tPm)6As2`iPOdxwLlAa|SuPiySD~_sy%nS^MyFgodX1z7-x?GE!Zv&IrY0SU1xOowu!e#zv?c7S%EFb(so*_JE;WN9u0U8Y?-Dn<TzNVa'
        'c9m)hl?k#Do9j?-jm9gGYe-n3CCIA+z!Q-#qMZpT8a@}PDaI8FQ%GAcBsQ0<pmpSfD4mXjkvLbdc$%(Y#%W@Qx0+nh0wke$J+o2HTCWRzi*&9)4c?<LkR2hH'
        'yQGADMdHwB2!Ugl%U{%d^0h|gx#W*R3o8=jy=P5{34=&3jlr~NXGnffP@+ohbE%Ai)Rkd&$}?!)`dl~zW=ehdNm(Ya5a&XgNLh2HA&rCx3vW)!8fOFCiSkEb'
        'IPEAG+Jt06-&Gb*0SSnfLU@y<)ar1aS>ZA%gt)>hD&;BQHsG8K=%&jleV2enhawiVMeNIUI-zSQ)ENBDENo^fnRGiTClweU@ddB5m0ZT7KogmyG7REDJvx{5'
        'xJ4uM@V5?P@qez+`7oYBi~bYRS0B0PCr%lRH1`NU8rbrV+YkW0tSsnK18i8N*EAH6MV~~WE3FWrMYFxl2r2gor3e5Xg%phBGXpvk$UW%~t3fz3u}&idgAn0R'
        'WEc9nMyccz1?kj`QDaUeUh~@K69$2`lD05O2BDcLUrZc`d~!K?I2<K6KXw{G5P9$t+7BM%&?H<wk5FQi3ipdL2AJmbndTF`0V$~Qn4kmNniS)TKpa)6j!^Nb'
        'R!ly<V9kT0HK8F2A~c77nr2`E;zaNf{IMXfX|_SDJVzGo)TY8U`KUv90LTZV!_Wj^bDfVqh?{d48|Vb!dQ(h7Xog%RN#LDM+)&I#po37MF+!@rbAB$_+n9v7'
        'IbVUK1bZOnlrE+w^e9TD!bx4=J;e+K^}`i2^bLSoygVPN;0?%e=teoqPRq8Kups3ffWi-OKDtjaa1qq1t<ZSk2(&I*$i17t5G$%sCt%|MJ9F43J#PWB!jnN8'
        'AUdn19M6EDLVt(8Fd*!Oh`u?@pcEl)K|KPGS&?FRgG@wJQpFRRCs{6MIWI{=C;4okmnfg?$fPVz0MI|-cJ{@j2Lw{#bFgfRGUtOIVo7*wDwGr%<4iFLre1;G'
        'g$|jzLpc}18E9_k3*bN0tG30Qh@Pkob|`~nRd$a2G&e#-fkho^8KMXdxA_<e4?uGXx&f3vTD>*-SP8;_4TN8V%2S)vi!n34-o@@1`}z>~ukcs<rhd5})3@61'
        'Ud%xDS1v%9dS}w~bbA8=2;iVKs~HMnlI6nC^XMs%Edf&`yR`h?G}DfKlg+cc=5UDV!sGrFZ`k90zul)V$lrbMw$!~JyARJBd8uBXn%DKW;(GnmZ0h)f6K*)Z'
        'srT_P_NRPCp1<B7w)>BoeP72kW#0hhU*o^X2JU*d-?mLVrW?}s+3=y;?$WOX56ybL>Q4K8+#FZmi{D>ezQtel+oxvS9A2!hKv!3wW5n9c{3`t>FeWT7R^tZ$'
        'z|w?x)ol9J^~VZaj}5blhebH&E%gNIJFlDWcsYD}T5X5b;k4VW$JnoibWdD;_uKERJ{phjue$ZN`w+If^{L0l<7Sn9DT&qf=Mexr9QSz1vF^4{yLCMOHnBe~'
        'qd9JNr(=D1zd`w@%iFFS+8Cnmq8~b&hL65$yEgTp&g)JFr5fF9)N351#Y&&VBoAOb(+>V&j>7AO*{He(>VZJH4XUfL1G^r^$qwi(E%hCytPT@&#2nM52GTdC'
        '_olP16Y87E>|wip7559v1B8u1Vk3Verj;SY&PT_c?U52XHa)kUfrXCRX6ObKx7J<6E6_#^FD&olt1*7GbVc7=iK1JKs=mPl)q}`;HeEkJP07&WIW|oLT^C~S'
        'sf~RD1PyeWQ0v2Fx!d+}wtMwF*1!1MkH7lUr=R`((=UJjqsPau{`Kpx{_u-0fA!bT|M-)~$It)qo6mpt%P)WS(=UGe=f}r)6p_K=Uw-%5KYxBX_V}nwef7pZ'
        '?wWBQ`)c>*|LKzd9pV#SzOLsyJlqiWoiq)ln@uO3PFIs}FfF(S2`GaZ(A(f|ELdxsfw>cdyz5nO2SpDTfS=qv-1N=v_$)0#(y6*9+h~bRM8f%jdn3_CHMq{T'
        'tzg2iZ5UcDz@qHXsFp+1cYUz2or2e#UV}lJ{hK-~m5-;}Z$A@W7;lLJ<r1A46v{~rvBemnhk!hR0!1inqnz#|>cX{+YgAN?bS6d+f0FA^2y-<h`|I&(JT88W'
        'M4Ou^?fCv4flaFu({7N>XBHWMc&5yHyRRD%*PG+m)$w)gPFEsb68Ugiuj^F1-4>bEyo~jwF4Ak3$?%P5<Z{_seQ<!iIqT;Q$uaf)#<6a8hjTlde`1B6z+i~S'
        'L0>_<Onv(034}h@*Q81|pLd)K?CI90X15zRFKd7shjF_3%)W2Gh5!ByWgnVx'
    ),
}

def _define_solver_code_rideshare_budget():
    global add_shared_reserve, arrays, policy_values, occupancy_blocks, occupancy_replay, solve_market, check_submission, np, sparse, math, time, ORIGINAL
    """Coupled extension of the twelve-hour ridesharing MDP with a shared premium-driver booking reserve."""
    import math
    import time
    import numpy as np
    from scipy import sparse

    ORIGINAL={'horizon_hours':12,'nonterminal_states':108,'terminal_states':1,'actions':216,'policy_probabilities':23328,'state_values':109,'policy_and_value_variables':23437}


    def add_shared_reserve(data,rng,capacity):
        if not 1<=capacity<=400:raise ValueError('Reserve must be a positive number of premium trip blocks, up to 400')
        weights=np.array([rng.uniform(.4,1.3) for _ in range(capacity+1)])
        data['model_variant']='coupled_extension'
        data['original_dimensions']=dict(ORIGINAL)
        data['shared_premium_reserve']={'maximum_blocks':capacity,'trips_per_block':6,'standard_wage_per_km':1.3,
            'initial_reserve_probability':(weights/weights.sum()).tolist(),
            'coupling':'Premium-pay driver trips in any of the three service areas debit the same daily reserve. The balance carries across the remaining clock hours. The opening balance is observed before the first pricing decision.'}
        return data


    def arrays(data):
        md=data['model_data'];r=data['shared_premium_reserve'];B=int(r['maximum_blocks']);H=md['horizon_hours']
        clock=[[s['id'] for s in md['states'] if s['time']==t] for t in range(H)];N=len(clock[0]);A=len(md['actions'])
        if any(len(st)!=N for st in clock) or B<1:raise ValueError('Inconsistent source clock/state dimensions')
        pay=np.array([[v>r['standard_wage_per_km'] for v in act['wage_per_km']] for act in md['actions']])
        initial=np.outer([md['initial_distribution'][s] for s in clock[0]],r['initial_reserve_probability'])
        if initial.shape!=(N,B+1) or not np.isfinite(initial).all() or min(initial.flat)<0 or abs(initial.sum()-1)>1e-9:raise ValueError('Initial reserve or regime probabilities')
        data_t=[]
        for t in range(H):
            rows=[md['transition_reward'][s] for s in clock[t]]
            reward=np.array([[v['reward'] for v in state] for state in rows]);served=np.array([[v['expected_served'] for v in state] for state in rows])
            debit=np.ceil((served*pay[None,:,:]).sum(axis=2)/r['trips_per_block']-1.e-12).astype(int)
            P=np.zeros((N,A,N));pos={s:i for i,s in enumerate(clock[t+1])} if t+1<H else {'terminal':0}
            for k,state in enumerate(rows):
                for a,row in enumerate(state):
                    for q in row['next']:P[k,a,pos[q['state']]]+=q['probability']
            if np.any(P<0) or not np.allclose(P.sum(axis=2),1,rtol=0,atol=1.e-9):raise ValueError('Invalid original transition probabilities')
            data_t.append((reward,debit,P))
        return clock,B,A,initial,data_t


    def policy_values(data,spec,choices=None):
        clock,B,A,initial,info=spec;N=len(clock[0]);H=len(clock);gamma=data['model_data']['gamma']
        future=np.zeros((N,B+1));bud=np.arange(B+1);best=[None]*H;vs=[None]*H;action_totals=0;residual=0.
        for t in reversed(range(H)):
            reward,debit,P=info[t];values=np.full((N,B+1,A),-np.inf)
            for s in range(N):
                expected=P[s]@future
                for a in range(A):
                    cost=debit[s,a]
                    if cost<=B:values[s,cost:,a]=reward[s,a]+gamma*expected[a,:B+1-cost]
            action_totals+=np.isfinite(values).sum()
            act=np.argmax(values,axis=2) if choices is None else choices[t]
            if act.shape!=(N,B+1) or np.any(act<0) or np.any(act>=A):raise ValueError('Inadmissible policy coordinates')
            val=np.take_along_axis(values,act[...,None],axis=2)[:,:,0]
            if not np.isfinite(val).all():raise ValueError('Action exceeds available reserve')
            if choices is None:residual=max(residual,np.max(values-val[:,:,None],initial=0))
            best[t]=act;vs[t]=val;future=val
        return best,vs,float((initial*vs[0]).sum()),int(action_totals),float(residual)


    def occupancy_blocks(spec):
        clock,B,A,initial,info=spec;bud=np.arange(B+1);offset=0;bl=[]
        for reward,debit,P in info:
            s,b,a=np.nonzero(bud[None,:,None]>=debit[:,None,:]);k=np.arange(offset,offset+len(s),dtype=np.int32);offset+=len(s)
            bl.append((s.astype(np.int32),b.astype(np.int32),a.astype(np.int32),k))
        return bl,offset


    def occupancy_replay(data,spec,bl,x):
        clock,B,A,required,info=spec;N=len(clock[0]);gamma=data['model_data']['gamma']
        if not np.isfinite(x).all() or min(x)<-1e-8:raise ValueError('Nonfinite or negative occupancy')
        worst=0.;objective=0.
        for t,(s,b,a,k) in enumerate(bl):
            reward,debit,P=info[t];mass=x[k];out=np.bincount(s*(B+1)+b,weights=mass,minlength=N*(B+1)).reshape(N,B+1)
            worst=max(worst,float(abs(out-required).max()));objective+=gamma**t*float(reward[s,a]@mass)
            next_p=np.zeros((N,B+1));remaining=b-debit[s,a]
            for j in range(N):next_p[j]=np.bincount(remaining,weights=mass*P[s,a,j],minlength=B+1)
            required=next_p
        return dict(passed=worst<=1.e-7,maximum_state_flow_residual=worst,objective_recomputed=objective)


    def solve_market(data,limit=3600):
        import gurobipy as gp
        start=time.monotonic();spec=arrays(data);clock,B,A,initial,info=spec;N=len(clock[0]);H=len(clock);gamma=data['model_data']['gamma']
        policy,vs,opt,cols,dp_error=policy_values(data,spec);bl,count=occupancy_blocks(spec);assert count==cols
        obj=np.concatenate([gamma**t*info[t][0][s,a] for t,(s,b,a,k) in enumerate(bl)])
        with gp.Model('city_premium_reserve_occupancy') as model:
            model.Params.OutputFlag=0;model.Params.Threads=2;model.Params.Method=1;model.Params.LPWarmStart=1
            X=model.addMVar(cols,lb=0)
            model.setObjective(obj@X,gp.GRB.MAXIMIZE)
            constraint=[];basis=np.full(cols,-1,dtype=np.int32)
            for t,(s,b,a,k) in enumerate(bl):
                rr=[s*(B+1)+b];cc=[k];vv=[np.ones(len(k))];chosen=(policy[t][s,b]==a);basis[k[chosen]]=0
                if t:
                    ps,pb,pa,pk=bl[t-1];_,debit,P=info[t-1];rem=pb-debit[ps,pa]
                    for j in range(N):
                        prob=P[ps,pa,j];active=prob>0
                        rr.append((j*(B+1)+rem)[active]);cc.append(pk[active]);vv.append(-prob[active])
                mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(N*(B+1),cols)).tocsr()
                rhs=initial.ravel() if t==0 else np.zeros(N*(B+1))
                constraint.append(model.addMConstr(mat,X,'=',rhs))
            model.update()
            X.VBasis=basis
            for block in constraint:block.CBasis=np.full(N*(B+1),-1,dtype=np.int32)
            model.Params.TimeLimit=max(.01,limit-(time.monotonic()-start)-min(20,limit*.02));model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise RuntimeError('Expanded native occupation LP did not reach optimality')
            values=X.X;verify=occupancy_replay(data,spec,bl,values)
            if not verify['passed'] or abs(opt-model.ObjVal)>1e-5 or abs(opt-verify['objective_recomputed'])>1e-5:raise ValueError((model.ObjVal,opt,verify))
            answer={};V={'terminal':0.}
            for t,states in enumerate(clock):
                for j,state in enumerate(states):
                    for b in range(B+1):
                        key=f'{state}|reserve={b}';answer[key]=int(policy[t][j,b]);V[key]=float(vs[t][j,b])
            if np.max(abs(vs[0][:,-1]-vs[0][:,0]))<1.e-6:raise ValueError('The shared reserve does not change the optimal market value')
            return dict(status='optimal',objective_value=opt,best_bound=float(model.ObjVal),policy_action_index=answer,value_function=V,
                   model_variant='coupled_extension',original_dimensions=dict(ORIGINAL),validation=verify,native_seconds=float(model.Runtime),native_status=int(model.Status),
                   solver_metadata={'actual_counts':{'variables':int(model.NumVars),'constraints':int(model.NumConstrs)},'full_bellman_action_inequalities_checked':cols,'bellman_residual':dp_error,
                       'objective_gain_from_largest_over_zero_reserve_by_initial_regime':(vs[0][:,-1]-vs[0][:,0]).tolist()})


    def check_submission(data,sub,ctx=None):
        try:
            spec=arrays(data);clock,B,A,initial,info=spec;pol=sub.get('policy_action_index');original=sub.get('value_function')
            if not isinstance(pol,dict):raise ValueError('Expected a pricing action for every clock, demand/supply regime and remaining reserve')
            choices=[]
            for states in clock:
                cols=[[pol[f'{s}|reserve={b}'] for b in range(B+1)] for s in states]
                if any(type(v) is not int for row in cols for v in row):raise ValueError('Nonintegral policy action')
                choices.append(np.array(cols))
            if len(pol)!=sum(v.size for v in choices):raise ValueError('Unknown policy coordinate')
            _,v,obj,_,_=policy_values(data,spec,choices);error=0.
            if isinstance(original,dict):
                if len(original)!=len(pol)+1 or original['terminal']!=0:raise ValueError('Terminal or value-function table size')
                for t,states in enumerate(clock):
                    field=np.array([[original[f'{s}|reserve={b}'] for b in range(B+1)] for s in states],dtype=float)
                    if not np.isfinite(field).all():raise ValueError('Nonfinite state value')
                    error=max(error,float(abs(field-v[t]).max()))
            if 'objective_value' in sub:
                supplied=float(sub['objective_value'])
                if not math.isfinite(supplied):raise ValueError('Nonfinite expected return')
                error=max(error,abs(supplied-obj))
            return dict(passed=error<=1.e-6,objective_recomputed=obj,maximum_value_residual=error,policy_states=len(pol),replayed_remaining_reserve=True)
        except (TypeError,ValueError,KeyError,IndexError) as ex:return dict(passed=False,violation=str(ex))


def _define_solver_code_rideshare_continuation():
    global future_balances, distinct_market_groups, recover_bellman, restricted_occupation, solve_market_continuations, np, os, time, sparse
    """Distinct post-decision distributions in the shared premium-trip MDP."""
    import os
    import time
    import numpy as np
    from scipy import sparse


    def future_balances(spec):
        clock,B,_,_,info=spec
        # A zero bit gap between attainable pathwise expenditures cannot distinguish
        # two available reserves. Positive support, not a probability tolerance,
        # determines which future expenditure paths are possible.
        future=[1]*len(clock[0]);bud=np.arange(B+1);maps=[];levels=[]
        for t in reversed(range(len(clock))):
            _,debit,P=info[t];spend=[]
            for s in range(len(future)):
                code=0
                supports=P[s]>0
                for a,fee in enumerate(debit[s]):
                    after=0
                    for j in np.flatnonzero(supports[a]):after|=future[j]
                    code|=after<<int(fee)
                spend.append(code)
            future=spend
            level=[np.flatnonzero([(bits>>i)&1 for i in range(min(bits.bit_length(),B+1))]) for bits in future]
            if any(len(v)==0 or v[0]!=0 for v in level):raise ValueError("A no-premium dispatch is required at each state")
            levels.insert(0,level);maps.insert(0,np.array([q[np.searchsorted(q,bud,side='right')-1] for q in level]))
        ids=[];offset=0
        for rows,lookup in zip(levels,maps):
            stage=[]
            for s,q in enumerate(rows):
                stage.append(offset+np.searchsorted(q,lookup[s]));offset+=len(q)
            ids.append(np.asarray(stage,np.int32))
        return levels,ids,offset


    def distinct_market_groups(spec,policy,values,gamma):
        clock,B,A,initial,info=spec;levels,vid,nv=future_balances(spec);N=len(clock[0]);ng=0;blocks=[]
        for t,(_,debit,P) in enumerate(info[:-1]):
            reward=info[t][0];kernels,labels=np.unique(P.reshape(-1,N),axis=0,return_inverse=True)
            labels=labels.reshape(N,A)
            # Same transition probabilities and the same economically distinguishable
            # successor balances designate exactly one expected continuation.
            nextrows,remclass=np.unique(vid[t+1].T,axis=0,return_inverse=True)
            M=len(nextrows);grid=len(kernels)*M
            best=np.full(grid,np.inf);representative=np.full(grid,-1,np.int32);rep_reward=np.zeros(grid)
            active_rows=[];active_key=[];active_rhs=[]
            for s,bud in enumerate(levels[t]):
                bi,a=np.nonzero(bud[:,None]>=debit[s]);b=bud[bi];rem=b-debit[s,a]
                key=labels[s,a]*M+remclass[rem];current=vid[t][s,b];rhs=reward[s,a]
                expected=P[s]@values[t+1]
                slack=values[t][s,b]-rhs-gamma*expected[a,rem]
                order=np.lexsort((a,slack,key));uniq=np.r_[True,key[order[1:]]!=key[order[:-1]]];ix=order[uniq]
                better=slack[ix]<best[key[ix]];ix=ix[better];q=key[ix]
                best[q]=slack[ix];representative[q]=current[ix];rep_reward[q]=rhs[ix]
                chosen=policy[t][s,b]==a
                active_rows.append(current[chosen]);active_rhs.append(rhs[chosen]);active_key.append(key[chosen])
            present=np.flatnonzero(representative>=0);rep=representative[present];rr=rep_reward[present]
            key_to_col=np.full(grid,-1,np.int32);kcols=np.arange(ng,ng+len(present),dtype=np.int32);key_to_col[present]=kcols
            ar=np.concatenate(active_rows);ac=key_to_col[np.concatenate(active_key)];ah=np.concatenate(active_rhs)
            # One binding real quote per current state is a warm basis. Also retain
            # an actual comparison using every feasible continuation distribution.
            redundant=np.isin(kcols,ac)
            rows=np.r_[ar,rep[~redundant]].astype(np.int32);cols=np.r_[ac,kcols[~redundant]].astype(np.int32)
            rhs=np.r_[ah,rr[~redundant]];mask=np.arange(len(rows))<len(ar)
            # Distinct at 12 decimal places gives a conservative check against extra
            # classes from the last few bits of the supplied floating-point kernel.
            _,rounded=np.unique(np.round(kernels,12),axis=0,return_inverse=True)
            econ=np.unique(rounded[present//M]*M+present%M).size
            blocks.append((nextrows[present%M],kernels[present//M],rows,cols,rhs,mask,econ))
            ng+=len(present)
        return nv,ng,blocks,levels,vid


    def recover_bellman(data,spec,policy,values,deadline):
        import gurobipy as gp
        H=len(spec[0]);gamma=data['model_data']['gamma'];nv,ng,blocks,levels,vid=distinct_market_groups(spec,policy,values,gamma)
        # Unique expectation equations first; all following rows compare real
        # admissible price/wage actions to the state opportunity value.
        edge_next=np.concatenate([q[0] for q in blocks]);prob=np.concatenate([q[1] for q in blocks])
        left=np.concatenate([q[2] for q in blocks]);right=np.concatenate([q[3] for q in blocks]);fi=np.concatenate([q[4] for q in blocks]);active=np.concatenate([q[5] for q in blocks])
        conservative=sum(q[6] for q in blocks);del blocks
        t=H-1;terminal=np.concatenate([vid[t][s,b] for s,b in enumerate(levels[t])]);term_rewards=np.concatenate([values[t][s,b] for s,b in enumerate(levels[t])])
        ncols=nv+ng;nrows=ng+len(left)+len(terminal);group_idx=np.arange(ng,dtype=np.int32);cuts=ng+np.arange(len(left),dtype=np.int32)
        row=np.concatenate([group_idx,np.repeat(group_idx,edge_next.shape[1]),cuts,cuts,np.arange(nrows-len(terminal),nrows,dtype=np.int32)])
        col=np.concatenate([nv+group_idx,edge_next.ravel(),left,nv+right,terminal])
        coef=np.concatenate([np.ones(ng),-prob.ravel(),np.ones(len(left)),np.full(len(left),-gamma),np.ones(len(terminal))])
        matrix=sparse.coo_matrix((coef,(row,col)),shape=(nrows,ncols)).tocsc();matrix.eliminate_zeros();del coef,row,col,edge_next,prob
        rhs=np.r_[np.zeros(ng),fi,term_rewards];sense=np.full(nrows,b'>');sense[:ng]=b'='
        cbasis=np.zeros(nrows,np.int32);cbasis[:ng]=-1;cbasis[cuts[active]]=-1;cbasis[-len(terminal):]=-1
        if np.sum(cbasis==-1)!=ncols:raise ArithmeticError('Incomplete Bellman basis')
        objective=np.r_[np.full(nv,1./nv),np.zeros(ng)]
        with gp.Env(empty=True) as env:
            env.setParam('OutputFlag',0);env.setParam('Threads',1)
            if os.environ.get('BENCHMARK_SOLVER_LOG'):
                env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG']+'.bellman');env.setParam('OutputFlag',1);env.setParam('LogToConsole',0)
            env.start()
            with gp.loadModel(env=env,numvars=ncols,numconstrs=nrows,obj=objective,lb=np.full(ncols,-gp.GRB.INFINITY),sense=sense,rhs=rhs,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
                del matrix,rhs,sense
                model.setAttr('VBasis',np.zeros(ncols,np.int32));model.setAttr('CBasis',cbasis);del cbasis
                model.Params.Method=1;model.Params.LPWarmStart=1;model.Params.TimeLimit=max(.01,deadline-time.monotonic()-2);model.optimize()
                if model.Status!=gp.GRB.OPTIMAL:raise RuntimeError(f'Bellman opportunity model stopped at {model.Status}')
                sol=np.asarray(model.getAttr('X'));val=sol[:nv].copy();del sol
                meta=dict(variables=model.NumVars,constraints=model.NumConstrs,matrix_nonzeros=model.NumNZs,
                          native_status=model.Status,seconds=model.Runtime,uniform_mean_state_value=model.ObjVal,
                          state_values=nv,unique_continuation_values=ng,unique_at_twelve_decimals=conservative,
                          retained_real_action_rows=nrows-ng,terminal_value_rows=len(terminal))
        # Full separation recomputes all original actions, independently of which
        # state happened to supply a representative for each continuation.
        maximum=0.;agreement=0.;action_count=0;future=np.zeros_like(spec[3]);bud=np.arange(spec[1]+1)
        for t in reversed(range(H)):
            reward,debit,P=spec[4][t];current=val[vid[t]];agreement=max(agreement,float(np.max(np.abs(current-values[t]))))
            for s in range(len(current)):
                cond=P[s]@future
                for a,cost in enumerate(debit[s]):
                    if cost<=spec[1]:
                        upper=reward[s,a]+gamma*cond[a,:len(bud)-cost]
                        maximum=max(maximum,float(np.max(upper-current[s,cost:],initial=0)))
                        action_count+=len(upper)
            future=current
        physical=float(np.sum(spec[3]*future))
        if max(agreement,maximum)>1.e-6:raise ValueError((agreement,maximum))
        meta.update(checked_all_original_actions=action_count,maximum_omitted_action_violation=maximum,
                    max_difference_from_reverse_dp=agreement,initial_market_expected_return=physical)
        return meta


    def restricted_occupation(data,spec,policy,values,deadline):
        import gurobipy as gp
        from rideshare_budget import occupancy_replay
        clock,B,A,initial,info=spec;N=len(clock[0]);gamma=data['model_data']['gamma'];stage=N*(B+1)
        md=data['model_data'];wages=np.array([a['wage_per_km'] for a in md['actions']])
        # Regional fares vary freely. Start with all uniform citywide wage quotes
        # and the DP-improving quote at every state. Full action pricing follows.
        pool=(wages==wages[:,:1]).all(axis=1);grid=np.arange(B+1);parts=[];mats=[];costs=[];warm=[];offset=0;pricing=0.
        for t,(reward,debit,P) in enumerate(info):
            affordable=grid[None,:,None]>=debit[:,None,:]
            chosen=policy[t][:,:,None]==np.arange(A)
            s,b,a=np.nonzero(affordable&(pool[None,None,:]|chosen));nc=len(s);cols=np.arange(nc,dtype=np.int32)
            k=offset+cols;offset+=nc;parts.append((s,b,a,k))
            rr=[t*stage+s*(B+1)+b];cc=[cols];vv=[np.ones(nc)];war=chosen[s,b,a];warm.append(np.where(war,0,-1).astype(np.int32))
            if t+1<len(info):
                rem=b-debit[s,a]
                for j in range(N):rr.append((t+1)*stage+j*(B+1)+rem);cc.append(cols);vv.append(-P[s,a,j])
            mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(len(info)*stage,nc)).tocsc();mat.eliminate_zeros()
            mats.append(mat);costs.append(gamma**t*reward[s,a])
        matrix=sparse.hstack(mats,format='csc');del mats;nr=matrix.shape[0]
        rhs=np.zeros(nr);rhs[:stage]=initial.ravel();objective=np.concatenate(costs)
        with gp.Env(empty=True) as env:
            env.setParam('OutputFlag',0);env.setParam('Threads',1)
            if os.environ.get('BENCHMARK_SOLVER_LOG'):
                env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG']+'.occupancy');env.setParam('OutputFlag',1);env.setParam('LogToConsole',0)
            env.start()
            with gp.loadModel(env=env,numvars=offset,numconstrs=nr,modelsense=gp.GRB.MAXIMIZE,obj=objective,rhs=rhs,sense=np.full(nr,b'='),constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
                del matrix;m=model
                m.setAttr('VBasis',np.concatenate(warm));m.setAttr('CBasis',np.full(nr,-1,dtype=np.int32));m.Params.Method=1;m.Params.LPWarmStart=1
                m.Params.TimeLimit=max(.01,deadline-time.monotonic()-2);m.optimize()
                if m.Status!=gp.GRB.OPTIMAL:raise RuntimeError(f'Occupation LP stopped at {m.Status}')
                x=np.asarray(m.getAttr('X'));verify=occupancy_replay(data,spec,parts,x);dual=np.asarray(m.getAttr('Pi')).reshape((len(info),N,B+1))
                out=dict(variables=m.NumVars,constraints=m.NumConstrs,matrix_nonzeros=m.NumNZs,native_status=m.Status,seconds=m.Runtime,
                         initial_market_expected_return=m.ObjVal,full_forward_replay=verify)
        priced=0
        for t,(reward,debit,P) in enumerate(info):
            after=dual[t+1] if t+1<len(info) else np.zeros_like(initial)
            for s in range(N):
                expected=P[s]@after
                for a,c in enumerate(debit[s]):
                    if c<=B:
                        gain=gamma**t*reward[s,a]+expected[a,:B+1-c]-dual[t,s,c:]
                        priced+=len(gain);pricing=max(pricing,float(np.max(gain,initial=0)))
        if pricing>1e-6 or not verify['passed']:raise ValueError((pricing,verify))
        out.update(priced_full_original_actions=priced,maximum_positive_reduced_cost=pricing)
        return out


    def solve_market_continuations(data,limit=3600):
        from rideshare_budget import arrays,policy_values,ORIGINAL
        start=time.monotonic();deadline=min(start+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
        spec=arrays(data);policy,values,opt,actions,_=policy_values(data,spec)
        occup=restricted_occupation(data,spec,policy,values,deadline)
        bell=recover_bellman(data,spec,policy,values,deadline)
        if max(abs(opt-bell['initial_market_expected_return']),abs(opt-occup['initial_market_expected_return']))>1.e-6:raise ValueError('The two separate optimizations disagree')
        answer={};V={'terminal':0.}
        for t,states in enumerate(spec[0]):
            for s,name in enumerate(states):
                for b in range(spec[1]+1):
                    key=f'{name}|reserve={b}';answer[key]=int(policy[t][s,b]);V[key]=float(values[t][s,b])
        c={key:bell[key] for key in ('variables','constraints','matrix_nonzeros')}
        return dict(status='optimal',objective_value=opt,best_bound=occup['initial_market_expected_return'],native_status=bell['native_status'],
                    policy_action_index=answer,value_function=V,model_variant='coupled_extension',original_dimensions=dict(ORIGINAL),
                    native_seconds=occup['seconds']+bell['seconds'],validation=occup['full_forward_replay'],
                    solver_metadata=dict(actual_counts=c,postdecision_bellman_lp=bell,distinct_original_occupancy_lp=occup,original_policy_actions=actions))


_COMPONENTS = {
    'solver_code/rideshare_continuation.py': _define_solver_code_rideshare_continuation,
    'solver_code/rideshare_budget.py': _define_solver_code_rideshare_budget,
    'generator.py': _define_generator,
    '_shared/policy_suite.py': _define__shared_policy_suite,
    '_shared/source_paths.py': _define__shared_source_paths,
    'solver_code/model_constraints.py': _define_solver_code_model_constraints,
    'solver_code/solver_repaired.py': _define_solver_code_solver_repaired,
}

if __name__ == '__main__':
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
