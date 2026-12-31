"""Recombine grouped Boolean envelopes and relocate line-indexed fixed costs.

Classify top-level conjunctions by field use. Only the order of trusted
proof fragments depends on this heuristic. Each implication and the full
cost equality must still be proved on the original models.
"""
import re

from whole.open_helpers import TACTIC


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Data.Complex.Exponential",
           "Mathlib.Tactic.Ring")


# The forward fragment proves one family from the reference. Its name
# binds the same family of candidate hypotheses in the reverse direction.
_FAMILIES = {
    "lowG": ("gen", """
        · intro g
          exact ⟨(gen g).1.1,(gen g).1.2,(gen g).2⟩"""),
    "demand square": ("bal", """
        · intro i
          rw [Finset.sum_add_distrib]
          exact (bus i).2.2.2"""),
    "rating useLine": ("thermal", """
        · intro e s
          exact ((lines e).2.2.1 s).1"""),
    "angleDiff useLine": ("ang", """
        · intro e
          exact ⟨(lines e).1,(lines e).2.1⟩"""),
    "reference": ("refV", """
        · intro i
          exact (bus i).1"""),
    "square voltage": ("volt", """
        · intro i
          have v := (bus i).2.1
          exact ⟨lt_of_lt_of_le (hd.2.1 i).1 v.1,v.1,v.2,(bus i).2.2.1⟩"""),
    "gatedSquare square useLine voltage": ("gated", """
        · intro e s
          have v := ((lines e).2.2.1 s).2
          cases s <;> exact ⟨v.1.1,v.1.2,v.2⟩"""),
    "admittance gatedSquare product": ("flows", """
        · intro e
          rw [div_mul_eq_mul_div]
          exact ⟨(lines e).2.2.2.1,(lines e).2.2.2.2.1⟩"""),
    "angleDiff trig useLine": ("cosine", """
        · intro e
          obtain ⟨lo,hi,_,_,_,_,bounds⟩ := (lines e).2.2.2.2.2.1
          refine ⟨(bounds false).1,(bounds false).2,?_,hi⟩
          rw [neg_add_eq_sub] at lo
          exact lo"""),
    "angleDiff sin trig useLine": ("sine", """
        · intro e
          obtain ⟨_,_,a,b,c,f,bounds⟩ := (lines e).2.2.2.2.2.1
          refine ⟨(bounds true).1,(bounds true).2,a,b,?_,f⟩
          rw [neg_mul,neg_add_eq_sub] at c
          exact c"""),
    "useLine weight": ("weights", """
        · intro e s
          have v := (lines e).2.2.2.2.2.2.1.1 s
          exact ⟨v.1,v.2.1⟩"""),
    "product sin trig voltage weight": ("prodV", """
        · intro e s
          have v := ((lines e).2.2.2.2.2.2.1.1 s).2.2
          simpa only [sinSelect,mul_comm] using And.intro v.1 v.2.1"""),
    "useLine voltage weight": ("bounds", """
        · intro e s
          have v := ((lines e).2.2.2.2.2.2.1.1 s).2.2.2.2
          simpa only [mul_comm] using And.intro v.1.1 (And.intro v.1.2 v.2)"""),
    "voltage weight": ("couple", """
        · intro e
          simpa only [diffBool] using (lines e).2.2.2.2.2.2.1.2"""),
    "product sin": ("tanV", """
        · intro e
          simpa only [Real.tan_eq_sin_div_cos] using (lines e).2.2.2.2.2.2.2.1.1"""),
    "gatedSquare product sin useLine voltage": ("cut", """
        · intro e
          have v := (lines e).2.2.2.2.2.2.2.1.2
          simpa only [sub_div,add_comm (d.angle e true) (d.angle e false),Bool.not_true,Bool.not_false]
            using And.intro (v true) (v false)"""),
    "current rating square useLine voltage": ("current", """
        · intro e
          have v := (lines e).2.2.2.2.2.2.2.2
          exact ⟨v.2.2.1,v.2.2.2,v.1⟩"""),
    "admittance current gatedSquare product": ("amp", """
        · intro e
          exact (lines e).2.2.2.2.2.2.2.2.2.1"""),
}
_FIELDS = {field for signature in _FAMILIES for field in signature.split()}


def _order(reference, compiled):
    if (compiled.get("observe") != "x"
            or compiled.get("raw_type") not in ("(GPlan p)", "(WholeReference.Plan p)")
            or not all(t in reference for t in ("def voltageCuts", "def trigEnvelopes", "def corners",
                                                "def line", "def trigBound", "d.leafLine"))):
        return None
    rows = compiled.get("feasible", "")
    # The renderer encloses each conjunct in parentheses. Ignore internal
    # conjunctions in the formulas, including guards in if-expressions.
    depth = 0
    cuts = []
    for i, c in enumerate(rows):
        if c == "∧":
            cuts.append((depth, i))
        depth += (c == "(") - (c == ")")
    if depth or not cuts:
        return None
    outer = min(cuts)[0]
    edges = [-1] + [i for level, i in cuts if level == outer] + [len(rows)]
    if len(edges) != len(_FAMILIES) + 1:
        return None
    order = []
    for a, b in zip(edges, edges[1:]):
        fields = _FIELDS.intersection(re.findall(r"\.(\w+)\b", rows[a+1:b]))
        order.append(" ".join(sorted(fields)))
    return order if set(order) == _FAMILIES.keys() else None


def applicable(reference, compiled):
    return _order(reference, compiled) is not None


def source(reference, compiled):
    order = _order(reference, compiled)
    if order is None:
        raise ValueError("expected separate line, voltage and corner-weight rows")
    names, proofs = zip(*(_FAMILIES[key] for key in order))
    script = _PROOF.replace("@forward@", "".join(proofs)).replace("@names@", ",".join(names[:14]) + ",\n                   " + ",".join(names[14:]))
    return TACTIC + script


_PROOF = """
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators

private theorem diffBool (f g : Bool → ℝ) (w : ℝ) :
    (∑ b, (f b - g b)) * w = w * (f false + f true - g false - g true) := by
  simp [Fintype.sum_bool]
  ring

private theorem sinSelect (b : Bool) (a c : ℝ) :
    Real.sin (if b then a else c) = if b then Real.sin a else Real.sin c := by
  cases b <;> rfl

private theorem relocate {G I : Type} [Fintype G] [Fintype I] [DecidableEq I]
    (bus : G → I) (q : I → Prop) [DecidablePred q] (cost : G → ℝ) :
    (∑ i, if q i then ∑ g, if bus g = i then cost g else 0 else 0) =
      ∑ g, if q (bus g) then cost g else 0 := by
  calc
    _ = ∑ i, ∑ g, if bus g = i then (if q i then cost g else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : q i <;> simp [h]
    _ = _ := by rw [Finset.sum_comm]; simp

private theorem transfer (p : GParam) (sense : (gold p).sense = (submitted p).sense)
    (sameRows : ∀ (d : GInput p), (gold p).accepts d → ∀ (x : GPlan p),
         (gold p).feasible d x ↔ (submitted p).feasible d x)
    (sameValue : ∀ (d : GInput p) (x : GPlan p), (gold p).value d x = (submitted p).value d x) :
    PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers sense
  · intro d hd x hx
    exact ⟨x,(sameRows d hd x).mp hx,rfl,(sameValue d x).symm⟩
  · intro d hd x hx
    exact ⟨x,(sameRows d hd x).mpr hx,rfl,sameValue d x⟩

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1900000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply transfer p rfl
    · intro d hd x
      dsimp only [gold,submitted,model] at hd ⊢
      ortopia_open hd [bit,cc,mag,between,trigBound,trigEnvelopes,corners,voltageCuts,line]
      dsimp only
      constructor
      · rintro ⟨lines,gen,bus⟩
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩@forward@
      · rintro ⟨@names@⟩
        refine ⟨?_,?_,?_⟩
        · intro e
          refine ⟨(ang e).1,(ang e).2,?_,?_,(flows e).2,?_,?_,?_,(current e).2.2,amp e,
                  (current e).1,(current e).2.1⟩
          · intro s
            obtain ⟨a,b,c⟩ := gated e s
            cases s <;> exact ⟨thermal e _,⟨a,b⟩,c⟩
          · have v := (flows e).1
            rw [div_mul_eq_mul_div] at v
            exact v
          · obtain ⟨lo,hi,lower,upper⟩ := cosine e
            obtain ⟨a,b,c,f,g,k⟩ := sine e
            refine ⟨?_,upper,c,f,?_,k,?_⟩
            · rw [neg_add_eq_sub]
              exact lower
            · rw [neg_mul,neg_add_eq_sub]
              exact g
            · intro s
              cases s
              · exact ⟨lo,hi⟩
              · exact ⟨a,b⟩
          · constructor
            · intro s
              refine ⟨(weights e s).1,(weights e s).2,?_,?_,?_,?_⟩
              · simpa only [mul_comm,sinSelect] using (prodV e s).1
              · simpa only [mul_comm,sinSelect] using (prodV e s).2
              · simpa only [mul_comm] using And.intro (bounds e s).1 (bounds e s).2.1
              · simpa only [mul_comm] using (bounds e s).2.2
            · simpa only [diffBool] using couple e
          · refine ⟨by simpa only [Real.tan_eq_sin_div_cos] using tanV e,?_⟩
            intro s
            cases s
            · simpa only [sub_div,add_comm (d.angle e true) (d.angle e false),Bool.not_false] using (cut e).2
            · simpa only [sub_div,add_comm (d.angle e true) (d.angle e false),Bool.not_true] using (cut e).1
        · intro g
          exact ⟨⟨(gen g).1,(gen g).2.1⟩,(gen g).2.2⟩
        · intro i
          refine ⟨refV i,⟨(volt i).2.1,(volt i).2.2.1⟩,(volt i).2.2.2,?_⟩
          have b := bal i
          rw [Finset.sum_add_distrib] at b
          exact b

    · intro d x
      dsimp only [gold,submitted,model]
      have dummy := True.intro
      ortopia_open dummy [bit]
      rw [relocate d.generatorBus (fun i => d.leafLine i = none) d.fixed]
      rw [Finset.sum_comm (f := fun i e => if d.leafLine i = some e then
        ∑ g, if d.generatorBus g = i then d.fixed g * (if x.useLine e then (1:ℝ) else 0) else 0 else 0)]
      have move (e : E p) := relocate d.generatorBus (fun i => d.leafLine i = some e)
        (fun g => d.fixed g * (if x.useLine e then (1:ℝ) else 0))
      simp only [move]
      rw [Finset.sum_comm (f := fun e g => if d.leafLine (d.generatorBus g) = some e then
        d.fixed g * (if x.useLine e then (1:ℝ) else 0) else 0)]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g _
      cases h : d.leafLine (d.generatorBus g) <;> simp [h]
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
