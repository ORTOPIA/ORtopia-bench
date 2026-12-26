import Repair
set_option autoImplicit false
noncomputable section
namespace Exact517
open MeasureTheory R15
open scoped ENNReal BigOperators

abbrev Record := (n : Nat) × ((Fin n → ℝ) × (Fin n → Prop))
abbrev par (T S : Nat) (Ω : Type) : GParam := ⟨T,S,Record,Ω⟩
def prefixLog (n : Nat) (a : Nat → ℝ) (b : Nat → Prop) : Record :=
  ⟨n, fun i => a i.val, fun i => b i.val⟩

variable {T S : Nat} {Ω : Type} [m : MeasurableSpace Ω]
def fit (a : @R15.Data (par T S Ω) m) : @R15.Data (par T S Ω) m where
  raw := { a.raw with history := prefixLog }
  μ := a.μ
  prob := a.prob
  measurable := a.measurable
  noAtom := a.noAtom

theorem chronological (a : @R15.Data (par T S Ω) m) (n : Nat) (q : Nat → ℝ) (b : Nat → Prop) :
    (@R15.read (par T S Ω) m (fit a)).history n q b = prefixLog n q b := by
  have hq : (fun i : Fin n => if i.val < n then q i.val else (0:ℝ)) =
      (fun i : Fin n => q i.val) := by
    funext i
    exact if_pos i.isLt
  have hb : (fun i : Fin n => i.val < n ∧ b i.val) = (fun i : Fin n => b i.val) := by
    funext i
    exact propext (and_iff_right i.isLt)
  change (⟨n, (fun i : Fin n => if i.val < n then q i.val else (0:ℝ)),
      (fun i : Fin n => i.val < n ∧ b i.val)⟩ : Record) = _
  exact congrArg (fun z => (⟨n,z⟩ : Record)) (Prod.ext hq hb)

/-- All finite-dimensional CDFs of fresh uniform draws, including across seasons. -/
def iid (a : @R15.Data (par T S Ω) m) : Prop :=
  ∀ n : Nat, ∀ t : Fin n → ℝ,
    a.μ {w | ∀ i : Fin n, a.raw.uniformDraw w i.val ≤ t i} =
      ∏ i : Fin n, ENNReal.ofReal (max 0 (min 1 (t i)))

theorem result (a : @R15.Data (par T S Ω) m) (h : iid a)
    (hd : (gold (par T S Ω)).accepts (@R15.read (par T S Ω) m (fit a))) :
    iid (fit a) ∧
    (∀ n q b, (@R15.read (par T S Ω) m (fit a)).history n q b = prefixLog n q b) ∧
    ∀ x v, PlanGraph.Reachable (@R15.interpreted (par T S Ω) m (gold (par T S Ω))) (fit a) x v ↔
      PlanGraph.Reachable (@R15.interpreted (par T S Ω) m (submitted (par T S Ω))) (fit a) x v :=
  ⟨h,chronological a,(@R15.result (par T S Ω) m).2 (fit a) hd⟩
end Exact517
#check Exact517.chronological
#print axioms Exact517.chronological
#check Exact517.result
#print axioms Exact517.result
