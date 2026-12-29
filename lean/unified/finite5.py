"""Source-side finite model compiler for five frozen formula-meaning manuscripts.

Generate ordinary Lean definitions over arbitrary finite sets of integer
*labels*. Never load or evaluate code from the manuscript. Only fixed Lean
tokens and generated identifiers can enter the output. No alignment between
these source fields and the official business-plan interface is inferred.
"""
import json
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import proof_limits
from whole import basis
from .partial51 import _audit

ROOT = Path(__file__).resolve().parent / "finite5"
PIN = "e8dd733e420a24b945214ebe7710fe7d2617e4cac49e8f5e2bda7c6490b3fb89"
TYPES = {"number": "ℝ", "nat": "ℕ", "bool": "Bool", "prop": "Prop"}
SYMBOLS = {"add": "+", "sub": "-", "mul": "*", "div": "/",
           "le": "≤", "lt": "<", "ge": "≥", "gt": ">"}
LOGIC = {"and": "∧", "or": "∨", "implies": "→"}


def digest(data):
    return sha256(data).hexdigest()


def check(valid, reason):
    if not valid:
        raise ValueError(reason)


def registry():
    data = (ROOT / "index.json").read_bytes()
    check(digest(data) == PIN, "finite model registry changed")
    return json.loads(data)


def canonical(obj):
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":"),
                      sort_keys=True).encode()


def conjunction(parts):
    return " ∧ ".join("(" + v + ")" for v in parts) or "True"


class Source:
    def __init__(self, model):
        check(model["version"] == "formula-meaning-1", "source version")
        self.axes = {name: "a" + str(i) for i, name in enumerate(model["axes"])}
        self.symbols = {s["id"]: (s, "v" + str(i))
                        for i, s in enumerate(model["symbols"])}
        check(len(self.symbols) == len(model["symbols"]), "duplicate symbol")
        self.children = {}
        self.ops = Counter()
        self.guards = []
        self.names = 0
        self.rows = []
        self.model = model

    def axis(self, a):
        return "↥(s." + self.axes[a] + ")"

    def declarations(self):
        out = ["structure Axes where"]
        out.extend("  " + a + " : Finset ℤ" for a in self.axes.values())
        for role, name in (("input", "Data"), ("decision", "Decision")):
            out.append("\nstructure " + name + " (s : Axes) where")
            if role == "input":
                for (parent, child), code in self.children.items():
                    out.append(f"  {code} : {self.axis(parent)} → Finset ({self.axis(child)})")
            for item, code in self.symbols.values():
                if item["kind"] == role:
                    domain = [self.axis(a) for a in item["axes"]]
                    out.append("  " + code + " : " +
                               " → ".join(domain + [TYPES[item["sort"]]]))
        return "\n".join(out)

    def expr(self, x, env, expected=None):
        term, sort = self.node(x, env)
        if sort == "nat":
            term, sort = "((" + term + " : ℕ) : ℝ)", "number"
            self.ops["naturalReal"] += 1
        if sort == "bool" and expected == "prop":
            term, sort = "(" + term + " = true)", "prop"
            self.ops["boolIsTrue"] += 1
        if sort == "bool" and expected == "number":
            term, sort = "(if " + term + " = true then (1 : ℝ) else (0 : ℝ))", "number"
            self.ops["boolIndicator"] += 1
        check(expected is None or sort == expected, "sort mismatch")
        return term, sort

    def pair(self, a, b, env):
        # Infer first, then convert mixed Boolean/numeric equality to an
        # indicator, preserving Boolean equality itself as Boolean equality.
        left, lt = self.expr(a, env)
        right, rt = self.expr(b, env)
        if lt == rt:
            return left, right, lt
        check("bool" in (lt, rt), "incompatible expression pair")
        target = rt if lt == "bool" else lt
        def lift(s):
            if target == "number":
                self.ops["boolIndicator"] += 1
                return "(if " + s + " = true then (1 : ℝ) else (0 : ℝ))"
            check(target == "prop", "bad truth value")
            self.ops["boolIsTrue"] += 1
            return "(" + s + " = true)"
        return (lift(left) if lt == "bool" else left,
                lift(right) if rt == "bool" else right, target)

    def node(self, x, env):
        if type(x) is int:
            self.ops["integer"] += 1
            return f"({x} : ℝ)", "number"
        if type(x) is str:
            x = ["at", x]
        op, *a = x
        self.ops[op] += 1
        def sub(i, target="number"):
            return self.expr(a[i], env, target)[0]
        if op == "at":
            item, field = self.symbols[a[0]]
            decision = item["kind"] == "decision"
            check(self.kind != "input" or not decision, "input reads decision")
            check(len(a)-1 == len(item["axes"]), "symbol arity")
            terms = [("x." if decision else "d.") + field]
            for index, axis in zip(a[1:], item["axes"]):
                label, code = env[index]
                check(label == axis, "axis mismatch")
                terms.append(code)
            return "(" + " ".join(terms) + ")", item["sort"]
        if op == "rat":
            p, q = a
            check(type(p) is int and type(q) is int and q > 0, "bad rational")
            return f"(({p} : ℝ) / ({q} : ℝ))", "number"
        if op in ("sum", "all", "some", "sumIn", "allIn"):
            name, axis = a[:2]
            self.names += 1
            key = "j" + str(self.names)
            scoped = op.endswith("In")
            check(len(a) == 3 + int(scoped), "invalid binder arity")
            if scoped:
                parents = [a[2]] if isinstance(a[2], str) else a[2]
                check(len(parents) == 1, "unsupported compound subset")
                parent, free = env[parents[0]]
                field = self.children.setdefault((parent, axis), "c" + str(len(self.children)))
                domain = "d." + field + " " + free
                binder = key + (" in " if op == "sumIn" else " ∈ ") + domain
            else:
                binder = key + " : " + self.axis(axis)
            sign, target = (("∑", "number") if op.startswith("sum") else
                            ("∃", "prop") if op == "some" else ("∀", "prop"))
            body = self.expr(a[-1], {**env, name: (axis, key)}, target)[0]
            return f"({sign} {binder}, {body})", target
        if op == "indexValue":
            return f"(({env[a[0]][1]}.val : ℤ) : ℝ)", "number"
        if op == "size":
            return f"(s.{self.axes[a[0]]}.card : ℝ)", "number"
        if op == "idxEq":
            (l_axis, l), (r_axis, r) = [env[k] for k in a]
            check(l_axis == r_axis, "cross-axis equality")
            return f"({l} = {r})", "prop"
        if op == "binary":
            v = sub(0)
            return f"({v} = (0 : ℝ) ∨ {v} = (1 : ℝ))", "prop"
        if op == "nat":
            return f"(∃ n : ℕ, (n : ℝ) = {sub(0)})", "prop"
        if op == "not":
            return "(¬ " + sub(0, "prop") + ")", "prop"
        if op in LOGIC:
            terms = [sub(i, "prop") for i in range(len(a))]
            check(len(a) >= 2 and (op != "implies" or len(a) == 2), "logical arity")
            return "(" + (" " + LOGIC[op] + " ").join(terms) + ")", "prop"
        if op == "eq":
            left, right, t = self.pair(*a, env)
            return f"({left} = {right})", "prop"
        if op == "ifProp":
            test = sub(0, "prop")
            left, right, t = self.pair(a[1], a[2], env)
            return f"(if {test} then {left} else {right})", t
        if op == "min":
            return f"(min {sub(0)} {sub(1)})", "number"
        if op in SYMBOLS:
            left, right = sub(0), sub(1)
            if op == "div":
                # In this family the sole denominator is |N| (1 - γ).
                # It is a data expression, outside every conditional/binder.
                check(self.kind == "objective" and not env and "x." not in right,
                      "unsupported dependent denominator")
                self.guards.append("(" + right + " ≠ (0 : ℝ))")
            return (f"({left} {SYMBOLS[op]} {right})",
                    "number" if op in ("add", "sub", "mul", "div") else "prop")
        raise ValueError("unsupported source operator")

    def compile_rows(self):
        definitions, inputs, restrictions, objectives = [], [], [], []
        for i, row in enumerate(self.model["formulas"]):
            self.kind = row["kind"]
            check(self.kind in ("input", "constraint", "objective"), "row kind")
            target = "number" if self.kind == "objective" else "prop"
            term = self.expr(row["expr"], {}, target)[0]
            code = f"row{i:03d}"
            decision = self.kind != "input"
            args = "(d : Data s)" + (" (x : Decision s)" if decision else "")
            definition = f"def {code} {{s : Axes}} {args} : {TYPES[target]} :=\n  {term}"
            definitions.append(definition)
            group = {"input": inputs, "constraint": restrictions, "objective": objectives}[self.kind]
            group.append(code + (" d x" if decision else " d"))
            self.rows.append(dict(id=row["id"], kind=self.kind, declaration=code,
                                  source_sha256=digest(canonical(row)),
                                  definition_sha256=digest(definition.encode())))
        check(len(objectives) == 1 and len({r["id"] for r in self.rows}) == len(self.rows),
              "need unique rows and one objective")
        return "\n\n".join(definitions), conjunction(inputs), conjunction(restrictions), objectives[0]

    def render(self, pid, source_hash):
        definitions, inputs, restrictions, objective = self.compile_rows()
        sense = self.model["sense"]
        check(sense in ("min", "max"), "direction")
        space = "Finite" + pid
        source = f"""import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic

namespace {space}
noncomputable section
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 4500

-- Raw manuscript: {source_hash}
{self.declarations()}

{definitions}

def inputs {{s : Axes}} (d : Data s) : Prop :=
  {inputs}

def feasible {{s : Axes}} (d : Data s) (x : Decision s) : Prop :=
  {restrictions}

def defined {{s : Axes}} (d : Data s) : Prop :=
  {conjunction(self.guards)}

def score {{s : Axes}} (d : Data s) (x : Decision s) : Option ℝ :=
  if defined d then some ({objective}) else none

-- Full source graph. An undefined objective stays undefined.
def sourceModel (s : Axes) : ModelJudge.Model (Data s) (Decision s) (Option ℝ) where
  Raw := fun _ => Decision s
  accepts := inputs
  feasible := feasible
  observe := fun _ x => x
  value := score
  sense := .{sense}

-- Restriction for clients requiring a real-valued objective.
def realModel (s : Axes) : ModelJudge.Model (Data s) (Decision s) ℝ where
  Raw := fun _ => Decision s
  accepts := fun d => inputs d ∧ defined d
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => {objective}
  sense := .{sense}

theorem sourceGraph {{s : Axes}} (d : Data s) (x : Decision s) (v : Option ℝ) :
    ModelJudge.Attains (sourceModel s) d x v ↔
      ({inputs}) ∧ ({restrictions}) ∧ score d x = v := by
  constructor
  · rintro ⟨hi, y, hy, h, hv⟩
    change y = x at h
    subst y
    exact ⟨hi, hy, hv⟩
  · rintro ⟨hi, hx, hv⟩
    exact ⟨hi, x, hx, rfl, hv⟩

theorem realGraph {{s : Axes}} (d : Data s) (x : Decision s) (v : ℝ) :
    ModelJudge.Attains (realModel s) d x v ↔
      ModelJudge.Attains (sourceModel s) d x (some v) := by
  rw [sourceGraph]
  constructor
  · rintro ⟨⟨hi, hd⟩, y, hy, h, hv⟩
    change y = x at h
    subst y
    refine ⟨hi, hy, ?_⟩
    rw [score, if_pos hd]
    exact congrArg some hv
  · rintro ⟨hi, hx, hv⟩
    by_cases hd : defined d
    · rw [score, if_pos hd] at hv
      exact ⟨⟨hi, hd⟩, x, hx, rfl, Option.some.inj hv⟩
    · rw [score, if_neg hd] at hv
      cases hv

theorem undefinedGraph {{s : Axes}} (d : Data s) (x : Decision s) :
    ModelJudge.Attains (sourceModel s) d x none ↔
      inputs d ∧ feasible d x ∧ ¬ defined d := by
  rw [sourceGraph]
  change (inputs d ∧ feasible d x ∧ score d x = none) ↔ _
  constructor
  · rintro ⟨hi, hx, hv⟩
    refine ⟨hi, hx, ?_⟩
    intro hd
    rw [score, if_pos hd] at hv
    cases hv
  · rintro ⟨hi, hx, hd⟩
    refine ⟨hi, hx, ?_⟩
    rw [score, if_neg hd]

theorem direction (s : Axes) :
    (sourceModel s).sense = .{sense} ∧ (realModel s).sense = .{sense} :=
  ⟨rfl, rfl⟩

end
end {space}
"""
        names = [space + "." + n for n in ("sourceGraph", "realGraph", "undefinedGraph", "direction")]
        source += "".join("#print axioms " + n + "\n" for n in names)
        info = dict(original_sha256=source_hash, lean_sha256=digest(source.encode()),
                    namespace=space, theorems=names, axes=self.axes,
                    symbols={k: code for k, (_, code) in self.symbols.items()},
                    subsets=[dict(parent=a, child=b, field=c)
                             for (a, b), c in self.children.items()],
                    rows=self.rows, row_counts=dict(Counter(r["kind"] for r in self.rows)),
                    sense=sense, operators=dict(self.ops), denominator_guards=self.guards,
                    observation="all-source-decisions", undefined_score="Option.none",
                    source_graph="sourceModel", defined_real_graph="realModel")
        return source, info


def compile_model(pid, raw):
    """Export a reproducible Lean file and its source-to-row binding."""
    item = registry()["entries"][pid]
    source_hash = digest(raw)
    check(item["original_sha256"] == source_hash, "different finite source")
    source, meta = Source(json.loads(raw)).render(pid, source_hash)
    check(meta["lean_sha256"] == item["lean_sha256"], "finite translation changed")
    check(digest(canonical(meta)) == item["binding_sha256"], "finite binding changed")
    return source, meta


def apply(pid, raw, lean, receipt, timeout=3600):
    if receipt.get("problem") != pid:
        return receipt
    prior = proof_limits.current_phase()
    try:
        idx = registry()
        if pid not in idx["entries"]:
            return receipt
        result = dict(status="unverified", scoring=False, original_sha256=digest(raw),
                      model_certified=False, official_alignment_proved=False,
                      source="formula-meaning-1", registry_sha256=PIN)
        receipt["finite_check"] = result
        item = idx["entries"][pid]
        if result["original_sha256"] != item["original_sha256"]:
            result.update(status="not-applicable", reason="different-source")
            return receipt
        if not lean:
            result["reason"] = "lean-unavailable"
            return receipt
        if timeout <= 0 or proof_limits.expired():
            result["reason"] = "timeout"
            return receipt
        source, meta = compile_model(pid, raw)
        core = (ROOT.parents[1] / "lean_equivalence" / "ModelJudge.lean").read_bytes()
        check(digest(core) == idx["core"], "ModelJudge changed")
        compiler = (lean if isinstance(lean, basis.rows.LeanWithImports)
                    else basis.with_mathlib(lean))
        proof_limits.mark_phase("finite-source-model")
        with proof_limits.attempt_window(timeout), TemporaryDirectory(prefix="ortopia-finite-") as tmp:
            work = Path(tmp)
            (work / "ModelJudge.lean").write_bytes(core)
            (work / "Source.lean").write_bytes(source.encode())
            flags = ["-Dlinter.unusedVariables=false", "-DmaxRecDepth=4500"]
            basis.rows.run_lean(compiler, work, flags + ["-o", "ModelJudge.olean", "ModelJudge.lean"])
            log = basis.rows.run_lean(compiler, work, flags + ["-o", "Source.olean", "Source.lean"])
            axioms = _audit(log, meta["theorems"])
        result.update(**meta, status="compiled", model_certified=True, audited=True,
                      model_judge_sha256=idx["core"], binding_sha256=item["binding_sha256"],
                      audit_sha256=digest(log.encode()), axioms=axioms,
                      modules=["ModelJudge.lean", "Source.lean"])
    except subprocess.TimeoutExpired:
        receipt["finite_check"]["reason"] = "timeout"
    except (OSError, ValueError, TypeError, RuntimeError, KeyError) as exc:
        receipt["finite_check"] = dict(status="unverified", scoring=False, original_sha256=digest(raw),
                                        reason="finite-compilation-failed", detail=str(exc)[:1300])
    finally:
        proof_limits.mark_phase(prior)
    return receipt
