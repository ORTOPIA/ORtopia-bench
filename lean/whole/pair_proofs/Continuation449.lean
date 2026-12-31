import PlanGraph
import Submission

/- Proof for the corrected transcription. The two public branches correspond
   to an arbitrary stage choice (including nonoptimal ones) and the rule
   obtained by repeatedly minimizing immediate plus continuation cost.
   At the horizon the payoff consists of actual expenditures only. -/
namespace Continuation449
open FleetContinuationScopes PlanGraph
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
attribute [local instance] Classical.propDecidable

open private moves score best consistency realizedCost coefficient baseData immediate from SelectedModel

variable {p : Parameter}

-- Original F1, F2, F3-F4 and F5, in the order used by the source AST.
def rows (s : State p) (v : Demand p) (x : Decision p) : Prop :=
  (∀ i, (∑ j, ∑ m, x.send i j m) = s i) ∧
  (∀ j, x.nextState j = ∑ i, ∑ m, x.send i j m) ∧
  (∀ i j l, x.send i j (some l) ≤ v i j l) ∧
  (∀ j, (∑ k, if x.segment j k then 1 else 0) = x.nextState j)

theorem rowsIff (d : Input p) (s : State p) (v : Demand p) (x : Decision p) :
    rows s v x ↔ moves d s v x := by
  constructor
  · rintro ⟨a,b,c,e⟩
    exact ⟨a,fun j => ⟨(b j).symm,(e j).symm⟩,c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨a,fun j => (b j).1.symm,c,fun j => (b j).2.symm⟩

def incompatible (d : Input p) (x : Decision p) : Prop :=
  ∃ i j l, d.allowed l = false ∧ x.send i j (some l) > 0

def total (d : Input p) (t : ℕ) (x : Decision p) : ℝ :=
  immediate d t x + ∑ j, ∑ k, d.slope (t+1) j k * (if x.segment j k then 1 else 0)

def extended (d : Input p) (t : ℕ) (x : Decision p) : WithTop ℝ :=
  if incompatible d x then ⊤ else (total d t x : WithTop ℝ)

theorem stageScore (d : Input p) (t : ℕ) (x : Decision p) :
    extended d t x = score .supplied d t x := by
  have bit (a : ℝ) (b : Bool) : a * (if b then 1 else 0) = if b then a else 0 := by
    cases b <;> simp
  simp only [extended,total,incompatible,score,coefficient,bit,gt_iff_lt]

def cheaper (d : Input p) (t : ℕ) (x y : Decision p) : Prop :=
  incompatible d y ∨ (¬incompatible d x ∧ total d t x ≤ total d t y)

theorem cheaperIff (d : Input p) (t : ℕ) (x y : Decision p) :
    cheaper d t x y ↔ score .supplied d t x ≤ score .supplied d t y := by
  rw [← stageScore, ← stageScore]
  by_cases hx : incompatible d x <;> by_cases hy : incompatible d y <;>
    simp [cheaper,extended,hx,hy]

def optimum (d : Input p) (t : ℕ) (s : State p) (v : Demand p) (x : Decision p) :=
  rows s v x ∧ ∀ y, rows s v y → cheaper d t x y

theorem optimumIff (d : Input p) (t : ℕ) (s : State p) (v : Demand p) (x : Decision p) :
    optimum d t s v x ↔ best .supplied d t s v x := by
  simp only [optimum,best,rowsIff d,cheaperIff]

-- Physical uniqueness on a supported observation is a condition of the data.
-- This does not force equal-slope private segment selections to coincide.
theorem uniqueOnSupport (d : Input p)
    (hd : (WholeReference.model p).accepts (.inr d))
    (t : ℕ) (ht : t < p.periods) (s : State p) (hs : (∑ i, s i) = p.fleet)
    (v : Demand p) (hv : 0 < d.mass t s v) (x y : Decision p)
    (hx : optimum d t s v x) (hy : optimum d t s v y) :
    x.send = y.send := by
  have data : baseData .supplied d := hd.1
  exact (data.2.2.2.2 t ht s hs).2.2.2 v hv x y
    ((optimumIff _ _ _ _ _).mp hx) ((optimumIff _ _ _ _ _).mp hy)

abbrev Strategy (p : Parameter) := ℕ → State p → Demand p → Decision p

def follow (d : Input p) (f : Strategy p) : ℕ → ℕ → State p → Prop :=
  Nat.rec (motive := fun _ => ℕ → State p → Prop)
    (fun _ _ => True)
    (fun _ cont t s => ∀ v, d.mass t s v > 0 →
      let x := f t s v
      optimum d t s v x ∧ cont (t+1) x.nextState)

def costs (d : Input p) (f : Strategy p) : ℕ → ℕ → State p → ℝ :=
  Nat.rec (motive := fun _ => ℕ → State p → ℝ)
    (fun _ _ => 0)
    (fun _ cont t s => ∑' v : Demand p,
      let x := f t s v
      d.mass t s v * (immediate d t x + cont (t+1) x.nextState))

theorem followIff (d : Input p) (f : Strategy p) (n t : ℕ) (s : State p) :
    follow d f n t s ↔ consistency .supplied d ⟨f⟩ n t s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    rw [consistency]
    constructor
    · intro h v hv
      have a := h v hv
      exact ⟨(optimumIff _ _ _ _ _).mp a.1,(ih _ _).mp a.2⟩
    · intro h v hv
      have a := h v hv
      exact ⟨(optimumIff _ _ _ _ _).mpr a.1,(ih _ _).mpr a.2⟩

theorem cumulative (d : Input p) (f : Strategy p) (n t : ℕ) (s : State p) :
    costs d f n t s = realizedCost d ⟨f⟩ n t s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    rw [realizedCost]
    change (∑' v : Demand p, d.mass t s v * (immediate d t (f t s v) +
      costs d f n (t+1) (f t s v).nextState)) = _
    apply tsum_congr
    intro v
    rw [ih]

theorem stageValue (z : StageInput p) (x : Decision p) :
    (submitted p).value (Sum.inl z) (Sum.inl x) =
      (WholeReference.model p).value (Sum.inl z) x := by
  change _ = score .supplied z.data z.period x
  rw [← stageScore]
  by_cases h : incompatible z.data x
  · rw [extended, if_pos h]
    unfold incompatible at h
    simp only [submitted, Sum.elim_inl, if_pos h]
    rfl
  · rw [extended, if_neg h]
    unfold incompatible at h
    simp only [submitted, Sum.elim_inl, if_neg h]
    rfl

theorem equivalent (p : GParam) :
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  refine equivalentOfTransfers ?_ ?_ ?_
  · rfl
  · intro d _ x hx
    cases d with
    | inl z =>
      change Decision p at x
      refine ⟨Sum.inl x, (rowsIff z.data z.state z.demand x).mpr hx, rfl, ?_⟩
      exact stageValue z x
    | inr z =>
      change Rule p at x
      refine ⟨Sum.inr x.act, (followIff z x.act p.periods 0 z.initial).mpr hx,rfl,?_⟩
      exact congrArg (fun a : ℝ => (a : WithTop ℝ)) (cumulative z x.act p.periods 0 z.initial)
  · intro d _ y hy
    change Decision p ⊕ Strategy p at y
    cases d with
    | inl z =>
      cases y with
      | inr f => exact False.elim hy
      | inl x =>
        exact ⟨x,(rowsIff z.data z.state z.demand x).mp hy,rfl,(stageValue z x).symm⟩
    | inr z =>
      cases y with
      | inl x => exact False.elim hy
      | inr f =>
        exact ⟨⟨f⟩,(followIff z f p.periods 0 z.initial).mp hy,rfl,
          congrArg (fun a : ℝ => (a : WithTop ℝ)) (cumulative z f p.periods 0 z.initial).symm⟩

end
end Continuation449
#print axioms Continuation449.rowsIff
#print axioms Continuation449.stageScore
#print axioms Continuation449.uniqueOnSupport
#print axioms Continuation449.followIff
#print axioms Continuation449.cumulative
#print axioms Continuation449.equivalent
