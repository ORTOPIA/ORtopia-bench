"""Generate and audit Lean obligations for native whole-model references."""
import re
from . import basis

HEADER = """import WholeReference
import Reformulation
import Pilot
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open WholeReference Pilot ModelJudge
open scoped BigOperators
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

@[simp] theorem nativeNatZero : (∃ n : Nat, (0 : ℝ) = (n : ℝ)) := ⟨0, Nat.cast_zero.symm⟩
@[simp] theorem nativeNatOne : (∃ n : Nat, (1 : ℝ) = (n : ℝ)) := ⟨1, Nat.cast_one.symm⟩
@[simp] theorem nativeNatCast (k : Nat) : (∃ n : Nat, (k : ℝ) = (n : ℝ)) := ⟨k, rfl⟩
theorem nativeGuardMismatch {p q : Prop} (atPoint : p → q) (disagrees : ¬ q) (admitted : p) : False :=
  disagrees (atPoint admitted)
theorem nativeSumNonnegative {n : Nat} {f : Fin n → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last n))
"""
PD = "(p : Parameter) (d : Input p)"
PDX = PD + " (x : (gradingModel p).Raw d)"
FINITE = ("Fin.forall_fin_succ", "Fin.exists_fin_succ", "Fin.sum_univ_succ", "Fin.isValue")


def bindings(kind):
    return (PD, "p d") if kind == "input" else (PDX, "p d x")


def conjunction(terms):
    return " ∧ ".join(terms) or "True"


def module(compiler, work, name, src):
    path = work / (name + ".lean")
    path.write_bytes(src.encode("utf-8"))
    return basis.rows.run_lean(compiler, work, ["-o", name + ".olean", path.name])


def build_predicates(profile, doc, terms):
    from .submit import expression
    imports = list(profile.imports)
    if any("Real.pi" in term for term in terms):
        imports.append("Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic")
    if any("Real.sqrt" in term for term in terms):
        imports.append("Mathlib.Data.Real.Sqrt")
    src = [*("import "+module for module in dict.fromkeys(imports)),HEADER, profile.supporting_lemmas,
           f"noncomputable abbrev gradingModel := {profile.coordinate_model}"]
    for i,(key,(_,_,kind,sort,accessor)) in enumerate(profile.symbols.items()):
        if sort.startswith("embedding:"):
            binder = PD if kind=="input" else PDX
            src.append(f"theorem embedding{i} {binder} : Function.Injective ({accessor}) := {profile.embeddings[key]}")
    def source_expression(tree,kind):
        return expression(tree,profile,{k:k for k in profile.symbols},
                          {k:info[1] for k,info in profile.symbols.items()},
                          {k:k for k in profile.axes},{},input_only=kind=="input")
    for kind,shape in profile.source_shapes.items():
        binder,_ = bindings(kind)
        sort = "ℝ" if kind=="objective" else "Prop"
        src.append(f"def shape_{kind} {binder} : {sort} := by classical exact {source_expression(shape,kind)}")
    parts = []
    for kind,meanings,source in profile.rows.values():
        if not isinstance(source,str):
            # Compile this published referee AST on its own coordinates. The
            # cover theorems below must still reconstruct the independently
            # pinned reference, including its accepts/feasible/value semantics.
            source=source_expression(source,kind)
        parts.append((kind,meanings,source))
    lhs = {"input":"(gradingModel p).accepts d", "constraint":"(gradingModel p).feasible d x", "objective":"(gradingModel p).value d x"}
    for prefix, group in [("gold", parts), ("sub", [(row["kind"], None, term)
                                                     for row,term in zip(doc["formulas"],terms,strict=True)])]:
        for i,(kind,_,expr) in enumerate(group):
            typ = "ℝ" if kind=="objective" else "Prop"
            binder, _ = bindings(kind)
            src.append(f"def {prefix}{i} {binder} : {typ} := by classical exact ({expr})")
        for kind in lhs:
            matching = [i for i,r in enumerate(group) if r[0]==kind]
            binder,args = bindings(kind)
            agg = conjunction([f"{prefix}{i} {args}" for i in matching])
            if prefix == "gold":
                relation = "=" if kind=="objective" else "↔"
                unfold = ", ".join(["gradingModel", *(profile.cover_unfold or profile.unfold),*[f"gold{i}" for i in matching],"and_assoc","and_comm","and_left_comm"])
                src.extend([f"theorem cover_{kind} {binder} : {lhs[kind]} {relation} ({agg}) := by",
                            profile.cover_proofs.get(kind, f"  first | rfl | solve | simp [{unfold}]")])
            else:
                typ = "Value p" if kind=="objective" else "Prop"
                src.append(f"def actual_{kind} {binder} : {typ} := {agg}")
    src += [f"""def submitted (p : Parameter) : Model (Input p) (Plan p) (Value p) where
  Raw := (gradingModel p).Raw
  accepts := actual_input p
  feasible := actual_constraint p
  observe := (gradingModel p).observe
  value := actual_objective p
  sense := .{doc["sense"]}"""]
    return "\n".join(src)


def findings(compiler, work, imports, names):
    if not names:
        return {}
    src = [*["import " + mod for mod in imports], *["#print axioms "+name for name in names],
           *["#reduce "+name+".status" for name in names]]
    out = basis.rows.run_lean(compiler,work,["--stdin"],"\n".join(src))
    basis.rows.audit(out,names)
    tags = re.findall(r"^(?:Pilot\.)?Status\.(equivalent|different|unknown)\s*$",out,re.M)
    if len(tags) != len(names):
        raise ValueError("Incomplete native Lean verdict")
    return dict(zip(names,tags,strict=True))


def point_args(kind, point):
    return " ".join(f"({x})" for x in (point[:2] if kind=="input" else point))


def row_find(i,j,kind,profile,guard_ids=(),candidate_kinds=()):
    from .submit_domains import valid_scope
    binder,args = bindings(kind)
    rel = "=" if kind=="objective" else "↔"
    defs = ", ".join([f"gold{j}", f"sub{i}", *profile.unfold])
    guarded = bool(guard_ids) and kind!="input"
    premise = valid_scope(kind)+" → " if guarded else ""
    term = f"∀ {binder}, {premise}(gold{j} {args} {rel} sub{i} {args})"
    src = [f"def edge_{i}_{j} : Finding ({term}) := by", "  classical", "  first",
           "  | apply Finding.equivalent", "    intro "+args+(" admitted" if guarded else "")]
    for n in guard_ids:
        src.append(f"    have nonzero{n} := Finding.proved domain{n} (by rfl) {args}"+(" admitted" if guarded else ""))
    src.append("    first | rfl")
    if guard_ids:
        src.append(f"          | solve | simp [{defs}, *] <;> ring")
    if profile.row_simp:
        src.append(f"          | solve | simp only [gold{j}, sub{i}, {', '.join(profile.row_simp)}]")
    src += [
           f"          | solve | simp [{defs}]",
           f"          | solve | norm_num [{defs}, and_assoc, and_comm, and_left_comm, mul_comm, mul_assoc, add_assoc]",
           f"          | solve | unfold gold{j} sub{i}; first | exact forall_comm | exact exists_comm "
           "| exact Finset.sum_comm | exact Finset.prod_comm | exact add_comm _ _ | exact mul_comm _ _",
           f"          | solve | unfold gold{j} sub{i}; ring",
           f"          | solve | unfold gold{j} sub{i}; simp only [{', '.join(profile.unfold)}]; ring"]
    finite = ", ".join(FINITE if profile.expand_witness_axes else ())
    for point in profile.witnesses:
        src.extend(["  | apply Finding.different", "    intro h", f"    have clash := h {point_args(kind,point)}"])
        if guarded:
            # Leave admission as an ordinary tactic goal, so rejecting this
            # particular witness backtracks to the next point or to unknown.
            src += ["    apply nativeGuardMismatch clash", "    · intro disagreement",
                    f"      solve | simp only [{defs}{', ' + finite if finite else ''}] at disagreement <;> norm_num [{finite}] at disagreement"]
            kinds=("input","constraint") if kind=="objective" else ("input",)
            ref=[f"cover_{k}" for k in kinds]+[f"gold{n}" for n,r in enumerate(profile.rows.values()) if r[0] in kinds]
            sub=[f"actual_{k}" for k in kinds]+[f"sub{n}" for n,k in enumerate(candidate_kinds) if k in kinds]
            src += ["    · first"]
            for direction,rows in (("left",ref),("right",sub)):
                ground=", ".join([*rows,*profile.row_simp,*profile.witness_simp,*FINITE])
                src += [f"      | {direction}; solve | simp only [{ground}] <;> norm_num [{ground}]"]
        else:
            src += [f"    solve | simp only [{defs}{', ' + finite if finite else ''}] at clash <;> norm_num [{finite}] at clash"]
    src.append("  | exact .unknown")
    return "\n".join(src)
