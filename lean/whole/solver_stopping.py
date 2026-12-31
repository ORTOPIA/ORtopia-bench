"""Eliminate a projected stock/debt trajectory for a history-based policy.

A policy measurable on the pullback of the masked history is measurable
on complete paths and constant on equal prefixes. Count all acceptable
offers up to each date using truncated subtraction, and prove that only
those made with positive stock affect revenue. Uniqueness then transfers
terminal equity pointwise, even for an infinite nonnegative integral.
"""
import re


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.Linarith")
_FAMILY = re.compile(r"\babbrev Plan \(p : Parameter\) := ([A-Za-z][A-Za-z0-9_]*)\.Policy p\b")


def _family(reference, compiled):
    family = _FAMILY.search(reference)
    rows = compiled.get("feasible", "")
    if (family and family[1] + ".model .finalSale p" in reference
            and compiled.get("observe") == "(Prod.fst x)"
            and "×" in compiled.get("raw_type", "") and "∫⁻" in compiled.get("value", "")
            and all(s in rows for s in ("Measurable", "Fin.castSucc", "Fin.succ", "Option.elim",
                                         ".Policy.price", ".Input.units", ".Input.debt"))):
        return family[1]
    return None


def applicable(reference, compiled):
    return _family(reference, compiled) is not None


def source(reference, compiled):
    family = _family(reference, compiled)
    if not family:
        raise ValueError("expected a projected final-sale policy")
    # Only the namespace of the pinned policy model enters the template.
    return _PROOF.replace("@family@", family)


_PROOF = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open @family@ MeasureTheory
open scoped BigOperators ENNReal
namespace Ledger

def preSum {n : ℕ} {α : Type} [AddCommMonoid α] (f : Fin n → α) (k : ℕ) :=
  ∑ i, if i.val < k then f i else 0
theorem step {n : ℕ} {α : Type} [AddCommMonoid α] (f : Fin n → α) (t : Fin n) :
    preSum f (t.val+1) = preSum f t.val + f t := by
  have once : f t = ∑ i : Fin n, if i.val = t.val then f i else 0 := by simp [Fin.val_inj]
  unfold preSum
  rw [once, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> first | omega | simp

variable {p : Parameter} (d : Input p) (x : Policy p)
abbrev Trace (p : Parameter) := Path p → Fin (p.periods+1) → ℕ × ℝ
def stock (w : Path p) (k : ℕ) :=
  d.units - preSum (fun i => if x.price i w ≤ w i then (1:ℕ) else 0) k
def cash (w : Path p) (i : T p) :=
  let s := stock d x w i.val
  x.price i w * ((s : ℝ) - ((s - (if x.price i w ≤ w i then 1 else 0) : ℕ) : ℝ))
def trace : Trace p := fun w i =>
  (stock d x w i.val, d.debt - preSum (cash d x w) i.val)
def advance (w : Path p) (i : T p) (r : ℕ × ℝ) :=
  let hit : ℕ := if 1 ≤ r.1 ∧ x.price i w ≤ w i then 1 else 0
  (r.1 - hit, r.2 - x.price i w * (hit : ℝ))

theorem start (w : Path p) : trace d x w 0 = (d.units, d.debt) := by
  simp [trace, stock, preSum]
-- Natural subtraction stops at zero even when further offers meet the price.
theorem sold (s : ℕ) (b : Prop) [Decidable b] :
    let a : ℕ := if b then 1 else 0
    let z : ℕ := if 1 ≤ s ∧ b then 1 else 0
    s-a = s-z ∧ (s:ℝ) - ((s-a:ℕ):ℝ) = z := by
  dsimp only
  by_cases h : b
  · cases s with
    | zero => simp [h]
    | succ n => simp [h, Nat.cast_add]
  · simp [h]

theorem evolves (w : Path p) (i : T p) :
    trace d x w i.succ = advance x w i (trace d x w i.castSucc) := by
  change (stock d x w (i.val+1), d.debt - preSum (cash d x w) (i.val+1)) =
    advance x w i (stock d x w i.val, d.debt - preSum (cash d x w) i.val)
  have hs : stock d x w (i.val+1) = stock d x w i.val - (if x.price i w ≤ w i then 1 else 0) := by
    unfold stock
    rw [step]
    omega
  rw [hs,step, ← sub_sub]
  dsimp only [advance,cash]
  have h := sold (stock d x w i.val) (x.price i w ≤ w i)
  rw [h.2,h.1]

def trajectory (r : Trace p) :=
  (∀ w, r w 0 = (d.units,d.debt)) ∧ (∀ w i, (r w i).1 ≤ d.units) ∧
  ∀ w (i : T p), r w i.succ = advance x w i (r w i.castSucc)
theorem realizes : trajectory d x (trace d x) :=
  ⟨start d x, fun _ _ => Nat.sub_le .., evolves d x⟩
theorem unique (r : Trace p) (h : trajectory d x r) : r = trace d x := by
  funext w i
  induction i using Fin.induction with
  | zero => exact (h.1 w).trans (start d x w).symm
  | succ i ih => rw [h.2.2, evolves, ih]

def policy :=
  (∀ i, Measurable (x.price i)) ∧
  (∀ i w v, (∀ j, j < i → w j = v j) → x.price i w = x.price i v) ∧
  (∀ i w, d.minimum ≤ x.price i w ∧ Option.elim d.maximum True (fun b => x.price i w ≤ b))
theorem upper (m : Option ℝ) (v : ℝ) :
    (∀ b, m = some b → v ≤ b) ↔ Option.elim m True (fun b => v ≤ b) := by
  cases m <;> simp [Option.elim]

-- Adapt the history argument in late187 to the split feasibility rows.
theorem adapted : (gold p).feasible d x ↔ policy d x := by
  let mask (t : T p) (w : Path p) : Path p := fun i => if i < t then w i else 0
  have meas : ∀ t, Measurable (mask t) := by
    intro t
    apply measurable_pi_lambda
    intro i
    by_cases hi : i < t
    · simp only [mask,if_pos hi]
      exact measurable_pi_apply i
    · simp only [mask,if_neg hi]
      exact measurable_const
  change (∀ t, @Measurable _ _ (MeasurableSpace.comap (mask t) inferInstance) _ (x.price t) ∧
    ∀ w, d.minimum ≤ x.price t w ∧ ∀ b, d.maximum = some b → x.price t w ≤ b) ↔ _
  constructor
  · intro h
    refine ⟨?_,?_,fun t w => ⟨((h t).2 w).1,(upper _ _).mp ((h t).2 w).2⟩⟩
    · intro t s hs
      obtain ⟨u,hu,e⟩ := (h t).1 hs
      rw [← e]
      exact meas t hu
    · intro t w v hwv
      have m : mask t w = mask t v := by
        funext i
        by_cases hi : i < t
        · exact (if_pos hi).trans ((hwv i hi).trans (if_pos hi).symm)
        · simp [mask,hi]
      obtain ⟨u,hu,e⟩ := (h t).1 (measurableSet_singleton (x.price t v))
      have z : mask t v ∈ u := by
        change v ∈ mask t ⁻¹' u
        rw [e]
        exact rfl
      have z' : w ∈ mask t ⁻¹' u := show mask t w ∈ u from m.symm ▸ z
      rw [e] at z'
      exact z'
  · rintro ⟨h,prior,caps⟩ t
    refine ⟨?_,fun w => ⟨(caps t w).1, (upper _ _).mpr (caps t w).2⟩⟩
    intro s hs
    refine ⟨(x.price t) ⁻¹' s,h t hs,?_⟩
    ext w
    change x.price t (mask t w) ∈ s ↔ x.price t w ∈ s
    rw [prior t (mask t w) w (fun i hi => if_pos hi)]

def equity (r : Trace p) :=
  ∫⁻ w, ENNReal.ofReal (max (-(r w (Fin.last p.periods)).2) 0) ∂d.joint

-- Compare the integrands before integrating. No finiteness assumption is needed.
theorem amount : (gold p).value d x = equity d (trace d x) := by
  let before (w : Path p) (t : T p) : ℕ :=
    ∑ i : T p, if i < t ∧ x.price i w ≤ w i then 1 else 0
  change (∫⁻ w, ENNReal.ofReal (max 0 ((∑ t : T p, x.price t w *
      (↑(d.units - before w t) - ↑(if t.val+1 < p.periods then
        (d.units - before w t) - (if x.price t w ≤ w t then 1 else 0) else
        (d.units - before w t) - (if x.price t w ≤ w t then 1 else 0)))) - d.debt)) ∂d.joint) = _
  unfold equity
  apply congrArg (MeasureTheory.lintegral d.joint)
  funext w
  apply congrArg ENNReal.ofReal
  have total (f : T p → ℝ) : preSum f (Fin.last p.periods).val = ∑ i, f i := by
    unfold preSum
    apply Finset.sum_congr rfl
    intro i _
    exact if_pos i.isLt
  dsimp only [trace]
  rw [total, neg_sub, max_comm]
  simp only [before, cash, stock, preSum, Fin.lt_def, ite_and, ite_self]

end Ledger
open Ledger

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1100000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d _ x hx
      obtain ⟨hm,ha,hc⟩ := (adapted d x).mp hx
      exact ⟨(x, Ledger.trace d x), ⟨hm, ha, hc, realizes d x⟩, rfl, (amount d x).symm⟩
    · intro d _ y hy
      change Policy p × Trace p at y
      rcases y with ⟨x,r⟩
      rcases hy with ⟨hm,ha,hc,hr⟩
      refine ⟨x, (adapted d x).mpr ⟨hm,ha,hc⟩, rfl, ?_⟩
      change (gold p).value d x = equity d r
      rw [Ledger.unique d x r hr, amount]
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
