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


def candidate_difference(direction,point,defs,compare,finite):
    p,d,x = (f"({t})" for t in point)
    return [f"    refine ModelJudge.Difference.refutes (ModelJudge.Difference.{direction} (a := gradingModel {p}) (b := submitted {p})",
            f"      {d} {x}",
            "      ?_ ?_ ?_) heq", f"    · solve | simp only [{defs}] <;> norm_num [{finite}]",
            f"    · solve | simp only [{defs}] <;> norm_num [{finite}]",
            "    · rintro ⟨_, y, hy, hp, hv⟩",
            "      " + (compare.replace("WITNESS",x) if compare else f"try (change y = {x} at hp; subst y)"),
            "      first",
            f"      | solve | simp only [{defs}] at hv <;> norm_num [{finite}] at hv",
            f"      | solve | simp only [{defs}] at hy <;> norm_num [{finite}] at hy",
            f"      | simp only [{defs}] at hy",
            f"        norm_num [{finite}] at hy",
            "        repeat' (have pieces : _ ∧ _ := hy; clear hy; obtain ⟨item, hy⟩ := pieces)",
            "        linarith"]


def whole_verdict(profile,doc,selected,guard_rows=(), *, whole_only=False):
    rows=doc["formulas"]; tags=list(profile.rows.values())
    finite = (*(FINITE if profile.expand_witness_axes else ()), *profile.row_simp)
    witness_defs = profile.witness_simp or ("gradingModel", *profile.unfold)
    if profile.witness_simp:
        witness_defs = ("cover_input", "cover_constraint", "cover_objective",
                        *(f"gold{i}" for i in range(len(tags))), *witness_defs)
    defs = ", ".join(["submitted","actual_input","actual_constraint","actual_objective",
            *[f"sub{i}" for i in range(len(rows))], *witness_defs, *finite])
    src=["""private theorem fromPointwise (p : Parameter)
    (hs : (gradingModel p).sense = (submitted p).sense)
    (hd : ∀ d, (gradingModel p).accepts d ↔ (submitted p).accepts d)
    (hf : ∀ d x, ((gradingModel p).accepts d ∨ actual_input p d) →
      ((gradingModel p).feasible d x ↔ (submitted p).feasible d x))
    (hv : ∀ d x, (((gradingModel p).accepts d ∧ (gradingModel p).feasible d x) ∨
      (actual_input p d ∧ actual_constraint p d x)) → (gradingModel p).value d x = (submitted p).value d x) :
    Reformulation.Obligations (gradingModel p) (submitted p) := by
  refine ⟨hs, hd, ?_, ?_⟩
  · exact Reformulation.transferOfMap (fun _ _ x _ => x)
      (fun d hi x hx => ⟨(hf d x (Or.inl hi)).mp hx, rfl, (hv d x (Or.inl ⟨hi,hx⟩)).symm⟩)
  · exact Reformulation.transferOfMap (fun _ _ x _ => x)
      (fun d hi x hx => ⟨(hf d x (Or.inr hi)).mpr hx, rfl, hv d x (Or.inr ⟨hi,hx⟩)⟩)

def localWhole : Finding (∀ p, Reformulation.Obligations (gradingModel p) (submitted p)) := by
  classical
  first"""]
    positive = ["""  | apply Finding.equivalent
    intro p
    apply fromPointwise
    · rfl"""]
    for kind in ["input","constraint","objective"]:
        _,args=bindings(kind)
        rel="=" if kind=="objective" else "↔"
        si=[i for i,r in enumerate(rows) if r["kind"]==kind]
        gj=[j for j,t in enumerate(tags) if t[0]==kind]
        positive += [f"    · intro {args[2:]}"+(" admitted" if kind!="input" else ""),f"      change _ {rel} actual_{kind} {args}", f"      rw [cover_{kind} {args}]"]
        # rw may close a definitionally identical goal directly.
        lemmas=[f"(Finding.proved edge_{i}_{j} (by rfl) {args}"+(" admitted" if i in guard_rows and kind!="input" else "")+")"
                for i,j in selected.items() if tags[j][0]==kind]
        folds=[f"actual_{kind}", *lemmas, "and_assoc","and_comm","and_left_comm"]
        submitted_defs = [f"actual_{kind}", *[f"sub{i}" for i in si], *[f"gold{j}" for j in gj]]
        conjunction_laws = ["and_assoc", "and_comm", "and_left_comm"]
        whole_conjunction = [*submitted_defs, *conjunction_laws,
                             "and_self", "true_and", "and_true"]
        direct = [*submitted_defs, *profile.unfold, *conjunction_laws]
        positive += ["      all_goals first", "        | rfl", f"        | solve | simp only [{', '.join(folds)}]"]
        if whole_only:
            positive.append(f"        | solve | simp only [{', '.join(whole_conjunction)}]")
            if profile.row_simp:
                positive.append(f"        | solve | simp only [{', '.join(whole_conjunction + list(profile.row_simp))}]")
        positive += [f"        | solve | norm_num [{', '.join(direct)}]",
                f"        | solve | simp only [{', '.join(direct)}]; ring"]
    negative = ["""  | apply Finding.different
    intro h"""]
    if profile.witnesses:
        p=f"({profile.witnesses[0][0]})"
        negative += [f"    have clash := (h {p}).sense", "    contradiction"]
    else:
        negative.append("    contradiction")
    for point in profile.witnesses:
        p,d=(f"({t})" for t in point[:2])
        negative += ["  | apply Finding.different", "    intro h", f"    have clash := (h {p}).domains {d}",
                f"    solve | simp only [{defs}] at clash <;> norm_num [{', '.join(finite)}] at clash"]
        for direction in ["refOnly","candOnly"]:
            negative += ["  | apply Finding.different","    intro h",f"    have heq := (h {p}).equivalent",
                    *candidate_difference(direction,point,defs,profile.compare_observation,", ".join(finite))]
    src += positive + negative if whole_only or len(selected)==len(rows)==len(tags) else negative + positive
    src.append("  | exact .unknown")
    if profile.coordinate_certificate:
        src += ["""private theorem nativeTrans {I P V : Type} {a b c : Model I P V}
    (h : Equivalent a b) (k : Equivalent b c) : Equivalent a c :=
  ⟨h.1.trans k.1, fun d => (h.2.1 d).trans (k.2.1 d), fun d x v => (h.2.2 d x v).trans (k.2.2 d x v)⟩
private theorem nativeSymm {I P V : Type} {a b : Model I P V} (h : Equivalent a b) : Equivalent b a :=
  ⟨h.1.symm, fun d => (h.2.1 d).symm, fun d x v => (h.2.2 d x v).symm⟩
def whole : Finding (∀ p, Reformulation.Obligations (WholeReference.model p) (submitted p)) :=
  match localWhole with
  | .equivalent h => .equivalent (fun p => Reformulation.obligations_iff_equivalent.mpr
      (nativeTrans (BRIDGE p).equivalent (h p).equivalent))
  | .different h => .different (fun k => h (fun p => Reformulation.obligations_iff_equivalent.mpr
      (nativeTrans (nativeSymm (BRIDGE p).equivalent) (k p).equivalent)))
  | .unknown => .unknown""".replace("BRIDGE",profile.coordinate_certificate)]
    else:
        src.append("def whole : Finding (∀ p, Reformulation.Obligations (WholeReference.model p) (submitted p)) := localWhole")
    return "\n".join(src)


def run(compiler,work,pid,profile,doc,terms,pairs,guards):
    import pairing
    from . import submit_domains
    module(compiler,work,"Predicates",build_predicates(profile,doc,terms))
    submit_domains.verify(compiler,work,profile,doc,guards)
    guard_rows={g.row for g in guards}
    base=["import Predicates",*(f"import Domains{i//12}" for i in range(0,len(guards),12)),"open WholeReference Pilot ModelJudge","open scoped BigOperators",
          "set_option linter.unusedVariables false","set_option linter.unreachableTactic false",
          "set_option linter.unnecessarySeqFocus false","noncomputable section"]
    coverage=["cover_input","cover_constraint","cover_objective",
              *(f"embedding{i}" for i,s in enumerate(profile.symbols.values()) if s[3].startswith("embedding:"))]
    out=basis.rows.run_lean(compiler,work,["--stdin"],"import Predicates\n"+"\n".join("#print axioms "+n for n in coverage))
    basis.rows.audit(out,coverage)
    if pairs is None:
        proof = whole_verdict(profile, doc, {}, guard_rows, whole_only=True)
        module(compiler, work, "NativeResult", "\n".join([*base, proof]))
        return {}, findings(compiler, work, ["NativeResult"], ["whole"])["whole"], {}
    states={}; modules=[]
    def certify(edges):
        for start in range(0,len(edges),24):
            chunk=edges[start:start+24]
            name=f"Edges{len(modules)}"; modules.append(name)
            kinds=[r["kind"] for r in doc["formulas"]]
            src=base+[row_find(i,j,kinds[i],profile,[n for n,g in enumerate(guards) if g.row==i],kinds) for i,j in chunk]
            module(compiler,work,name,"\n".join(src))
            verdicts=findings(compiler,work,[name],[f"edge_{i}_{j}" for i,j in chunk])
            states.update({(i,j):verdicts[f"edge_{i}_{j}"] for i,j in chunk})
    def match():
        matrix=[[states.get((i,j),"unknown") for j in range(len(profile.rows))] for i in range(len(terms))]
        return pairing.forced_matches(matrix)
    certify(pairs)
    selected=match()
    module(compiler,work,"NativeResult","\n".join([*["import "+m for m in modules],*base,whole_verdict(profile,doc,selected,guard_rows)]))
    whole=findings(compiler,work,["NativeResult"],["whole"])["whole"]
    if whole=="equivalent" and len(terms)==len(profile.rows) and len(selected)<len(terms):
        # A whole-model proof with a failed advertised row pairing may identify
        # a pure permutation of the descriptions. Only kernel proofs can
        # distinguish that case from an unverified individual formula.
        occupied=set(selected.values())
        missing=[(i,j) for i,row in enumerate(doc["formulas"]) if i not in selected
                 for j,(kind,_,_) in enumerate(profile.rows.values()) if j not in occupied and
                 row["kind"]==kind and (i,j) not in states]
        if missing:
            certify(missing)
            selected=match()
    return states,whole,selected
