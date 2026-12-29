"""Compile source-domain models without inventing a public input coordinate.

This route proves a theorem about two representations of a source AST. It is
not a proof of equivalence to the reference or of a LaTeX interpretation.
Only numbers assigned by this module are inserted in Lean syntax.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile
import json
import re
import os

import proof_limits
from whole import basis

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ROLES = {"input": "domain", "definition": "definition", "constraint": "constraint"}
BIND = set("forall exists lambda sum prod sup inf integral image setOf limit".split())
BIN = set("eq ne lt le gt ge implies iff pow sub div in subset union inter diff mod pair mapsto mapstoOn compose index integralUnder given distributed".split())
ONE = set("neg abs ceil floor sqrt exp log sin cos tan not card indicator maxOf minOf supOf infOf transpose inverse closure complement first second factorial".split())
MANY = set("and or add mul tuple set list cartesian max min apply at sequence cases".split())
CONST = set("Real Nat Int Bool Prop PositiveReal NonnegativeReal PositiveNat EmptySet True False Infinity Pi Undefined".split())
PIN = "5cfd1786a83a1b57aa52d194974d7f90485a742472b24662392d6e9bd093f43a"


def digest(b):
    return sha256(b).hexdigest()


def insist(value, why):
    if not value:
        raise ValueError(why)


def unpack(raw):
    def pairs(rows):
        out = dict(rows)
        insist(len(out) == len(rows), "duplicate key")
        return out
    def bad(_):
        raise ValueError("invalid number")
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=bad)


def canonical(v):
    return json.dumps(v, ensure_ascii=False, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()


class Terms:
    """Injective curried tree encoding. Keep application, scope and binding distinct."""
    def __init__(self, symbols, operators):
        self.symbols = set(symbols)
        self.ops = operators
        self.table = []
        self.lookup = {}
        self.names = {}
        self.nodes = 0
        self.depth = 0

    def atom(self, label):
        tag = canonical(label)
        if tag not in self.lookup:
            self.lookup[tag] = len(self.table)
            self.table.append(label)
        return ("atom", self.lookup[tag])

    def app(self, label, args):
        value = self.atom(label)
        for a in args:
            value = ("app", value, a)
        return value

    def var(self, v):
        insist(isinstance(v, str) and v, "empty binder")
        return self.names.setdefault(v, len(self.names))

    def encode(self, t, env=(), hi=False):
        self.nodes += 1
        self.depth = max(self.depth, len(env))
        insist(self.nodes < 150000 and len(env) < 128, "term limit")
        if not hi and type(t) is int:
            return self.atom(["integer", t])
        insist(type(t) is list and t and isinstance(t[0], str), "invalid term")
        op, args = t[0], t[1:]
        def recur(a):
            return self.encode(a, env, hi)
        if hi:
            if op == 'id':
                insist(len(args) == 1 and isinstance(args[0], str), "invalid identifier")
                n = args[0]
                if n in env:
                    return ("localVar", self.var(n))
                insist(n in self.ops or n in self.symbols, "unbound id " + n)
                return self.atom(["token", t])
            if op == 'literal':
                insist(len(args) == 1 and type(args[0]) in (int,str), 'literal')
                return self.atom(["token", t])
            if op == 'bind':
                insist(len(args) == 2 and isinstance(args[0], list) and args[0], "binder")
                names = args[0]
                insist(len(set(names)) == len(names), "duplicate binder")
                body = self.encode(args[1], tuple(reversed(names)) + env, True)
                for n in reversed(names):
                    body = ("bind", self.var(n), body)
                return self.app(["bind-list",len(names)], [body])
            if op == 'binary':
                insist(len(args) == 3 and args[0] in ("+","-","*","/","@","**"), "binary")
                return self.app(["binary",args[0]], [recur(a) for a in args[1:]])
            comparators = ("<",">","<=",">=","==","!=","=")
            if op == "comparison":
                insist(len(args) >= 2 and all(isinstance(x,list) and len(x)==2 and x[0] in comparators
                                              for x in args[1:]), "malformed comparison")
            elif op in comparators or op == "negative":
                insist(len(args)==1,"unary operation")
            elif op == "apply":
                insist(len(args)>=1,"missing function")
            else:
                insist(op=='tuple', "unexpected tree " + op)
        elif op in ("s", "v", "c"):
            insist(len(args) == 1 and args[0] in {"s": self.symbols, "v": env, "c": CONST}[op],
                   "unknown name " + str(t)[:60])
            if op == 'v':
                return ("localVar", self.var(args[0]))
            return self.atom(["token", t])
        elif op in BIND:
            insist(len(args)==3 and args[0] not in env, "invalid binding")
            name,d,b = args
            return self.app(["quantifier",op],[recur(d),("bind", self.var(name), self.encode(b,(name,)+env))])
        elif op in MANY:
            insist(len(args) >= (0 if op in ('set','tuple','list') else 2), "invalid arity")
        else:
            arity = 2 if op in BIN else 1 if op in ONE else 3 if op=='if' else self.ops.get(op,{}).get('arity')
            insist(len(args)==arity, "invalid arity of " + op)
        return self.app(["apply",op,len(args)], [recur(a) for a in args])

    def restore(self, t, hi=False):
        rev = list(self.names)
        def decode(x, env):
            if x[0] == 'localVar':
                insist(x[1] in env, "escaped variable")
                return ['id' if hi else 'v', rev[x[1]]]
            args = []
            while x[0] == "app":
                args.append(x[2])
                x = x[1]
            args.reverse()
            insist(x[0] == 'atom', "unapplied binder")
            label = self.table[x[1]]
            op = label[0]
            if op in ("integer", "token"):
                insist(not args, "applied literal")
                return label[1]
            if op == 'quantifier':
                d, b = args
                insist(b[0]=='bind', "missing binder")
                return [label[1],rev[b[1]],decode(d,env),decode(b[2],(b[1],)+env)]
            if op == 'bind-list':
                b, = args
                names = []
                for _ in range(label[1]):
                    insist(b[0]=='bind', "missing binder")
                    names.append(rev[b[1]])
                    env = (b[1],)+env
                    b = b[2]
                return ['bind',names,decode(b,env)]
            prefix = ["binary",label[1]] if op == "binary" else [label[1]]
            return prefix+[decode(a,env) for a in args]
        return decode(t, ())


def render(t, indexed=False, env=()):
    tag = t[0]
    if tag == "atom":
        return f"(.atom {t[1]})"
    if tag == "localVar":
        return f"(.slot {t[1]} {env.index(t[1])})" if indexed else f"(.localVar {t[1]})"
    if tag == "bind":
        return f"(.bind {t[1]} {render(t[2],indexed,(t[1],)+env)})"
    return f"(.app {render(t[1],indexed,env)} {render(t[2],indexed,env)})"


def compile_sheet(raw, transcription):
    src = unpack(raw)
    ins = transcription
    hi = ins['format'] == 'named-application'
    insist(ins['format'] in ('prefix','named-application'), "bad notation")
    insist(src['version']=='structured-math-1' and src['sense'] in ('min','max'), "source format")
    insist(ins['source_sha256']==digest(raw), "source differs")
    decl = [s['id'] for s in src['symbols']]
    ids = [f['id'] for f in src['formulas']]
    insist(all(isinstance(v,str) and v.strip() for v in decl+ids), "empty symbol or formula identifier")
    insist(len(ids)==len(set(ids)) and set(ids)==set(ins['rows']), "lost or duplicate row")
    insist(len(set(decl))==len(decl), "duplicate symbol")
    if not hi:
        for name, op in ins['operators'].items():
            insist(name not in BIN|ONE|MANY|BIND|{'s','v','c','if'} and re.fullmatch('[A-Za-z][A-Za-z_0-9]{0,48}',name)
                   and type(op['arity']) is int and 0 < op['arity'] < 32 and len(op['meaning']) >= 3, "operator declaration")
    builder = Terms(decl,ins['operators'])
    declarations = ["import SourceKernel","open SourceKernel","set_option autoImplicit false",
                    "set_option maxRecDepth 12000","set_option maxHeartbeats 16000000"]
    roles = []
    goal = None
    trace = []
    for i,f in enumerate(src['formulas']):
        term = ins['rows'][f['id']]
        t = builder.encode(term,hi=hi)
        insist(canonical(builder.restore(t,hi))==canonical(term), "source AST roundtrip")
        if f['kind']=='objective':
            insist(goal is None,"duplicate objective")
            goal = i
        else:
            roles.append((i,ROLES[f['kind']]))
        src_expr, code_expr = render(t), render(t,True)
        declarations.extend([f"def t{i} : Term := {src_expr}",f"def c{i} : Code := {code_expr}"])
        trace.append(dict(id=f['id'],position=i,kind=f['kind'],formula_sha256=digest(canonical(f)),
                          term_sha256=digest(canonical(term)),code_sha256=digest(code_expr.encode())))
    insist(goal is not None,"missing objective")
    for name,typ,pre in [('namedSheet','Term','t'),('indexedSheet','Code','c')]:
        # Keep elaboration of nested products local even on 100+ row models.
        rows = [f"({i},.{role},{pre}{i})" for i,role in roles]
        parts = ["[" + ",".join(rows[i:i+6]) + "]" for i in range(0,len(rows),6)]
        listed = " ++ ".join(parts) or "[]"
        declarations.append(f"def {name} : Sheet {typ} := ⟨({listed}),({goal},{pre}{goal}),.{src['sense']}⟩")
    declarations.append("""
theorem checkedSlots : transform (lower (fun _ => 0)) namedSheet = indexedSheet := by rfl
theorem checkedRecovery : transform recover indexedSheet = namedSheet := by
  rw [← checkedSlots, inverseSheet]
theorem checkedSourceGraph {I X P V D : Type} (k : Contract I X P V D) :
    PlanGraph.Strict.AllFeasible (source k namedSheet) (executable k indexedSheet) :=
  graphPreserved namedSheet indexedSheet checkedSlots k
#print axioms checkedSlots
#print axioms checkedRecovery
#print axioms checkedSourceGraph
""")
    code = '\n'.join(declarations).encode()
    meta = dict(source_sha256=digest(raw),sense=src['sense'],symbols=len(decl),row_count=len(ids),
                kinds=dict(Counter(r['kind'] for r in trace)),rows=trace,operators=len(ins['operators']),
                term_nodes=builder.nodes,max_binding_depth=builder.depth,compiled_sha256=digest(code))
    table = dict(identifiers=list(builder.names),atoms=builder.table,roles=roles,objective=goal,
                 operators=ins['operators'],notes=ins.get('notes'),declarations=src['symbols'])
    meta['dictionary_sha256']=digest(canonical(table))
    return code,table,meta


def verify(code,lean):
    files = [ROOT/'lean_equivalence/ModelJudge.lean',ROOT/'whole/PlanGraph.lean',HERE/'SourceKernel.lean']
    pins = {"SourceKernel.lean": "22589386a72e3fa7646f1cfa8fe6b83e5b8d88683a83f391a15e861708de6c58",
            "ModelJudge.lean": "58ae8024092e81a989f5774be7ab914b73988e3f9268758932b4e31bc0d1988b",
            "PlanGraph.lean": "c4608193d73efcbc01c61a89840c891ade29b12437b9615aaecbff704b62fa0e"}
    files = {f.name:f.read_bytes() for f in files}
    audits = {name:digest(raw) for name,raw in files.items()}
    insist(audits == pins, "source kernel binding changed")
    compiler = str(Path(lean).resolve()) if Path(lean).exists() else str(lean)
    with tempfile.TemporaryDirectory(prefix='source-terms-') as tmp:
        work = Path(tmp)
        for name,raw in files.items():
            (work/name).write_bytes(raw)
            basis.rows.run_lean(compiler,work,['-o',Path(name).stem+'.olean',name])
        (work/'Translated.lean').write_bytes(code)
        log=basis.rows.run_lean(compiler,work,["-s","65536","Translated.lean"])
        basis.rows.audit(log,['checkedSlots','checkedRecovery','checkedSourceGraph'])
        insist("sorryAx" not in log and "uses 'sorry'" not in log,"partial proof")
    return dict(lean_audit_sha256=digest(log.encode()),modules=audits)


def transcription_root():
    return Path(os.environ.get('ORTOPIA_SOURCE_MODELS') or HERE / 'source_models')


def apply(pid,raw,lean,receipt,timeout=3600):
    base = transcription_root()
    check = dict(status="unverified",scoring=False,reference_compared=False,
                 latex_equivalence_proved=False,scope="source-ast-to-indexed-model",
                 requires_symbol_interpretation=True)
    receipt['source_model']=check
    try:
        reg=(HERE/'source_models.json').read_bytes()
        insist(digest(reg)==PIN,"incorrect registry")
        info=unpack(reg).get(pid)
        if not info or digest(raw)!=info['source_sha256']:
            check.update(status="not-applicable")
            return receipt
        if not base.is_dir():
            check.update(status='not-installed')
            return receipt
        data=(Path(base)/(pid+'.json')).read_bytes()
        insist(digest(data)==info['sha256'],"changed transcription")
        code,table,meta=compile_sheet(raw,unpack(data))
        insist(meta['compiled_sha256']==info['lean'] and meta['dictionary_sha256']==info['dictionary'],"changed binding")
        with proof_limits.attempt_window(timeout):
            cert=verify(code,lean)
        check.update(**meta,**cert,status='compiled',roundtrip=True,indexed_graph_preserved=True,
                     audit=info['review'],transcript_sha256=info['sha256'])
    except (OSError, ValueError, RuntimeError, TypeError, IndexError, KeyError, RecursionError,subprocess.SubprocessError) as ex:
        check.update(status='unverified',detail=str(ex)[:1300])
    return receipt
