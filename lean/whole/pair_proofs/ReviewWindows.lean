import PlanGraph
import Submission
import Mathlib.Order.LiminfLimsup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace ReviewWindows
open WholeReference PlanGraph Classical Filter
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {p : Parameter} {d : Input p}
structure Law (d : Input p) : Prop where
  mono : ∀ {A B : p.Omega → Prop}, d.almostSure A → (∀ w, A w → B w) → d.almostSure B
  divide : ∀ (X : p.Omega → ℝ) (t : ℝ), 0 < t → d.expect (fun w => X w / t) = d.expect X / t
  tail : ∀ f, d.limsup f = Filter.limsup f atTop
def inTransit (d : Input p) (s : ℝ) (t : ℕ) (w : p.Omega) (k : ℕ) :=
  if k+1 < d.lead then d.arrival s w (t+1+k) else 0
def forecast (d : Input p) (s : ℝ) (t : ℕ) :=
  d.conditional (fun v => d.stock s v t) (inTransit d s t)
    (fun v => max (d.stock s v (t+d.lead-1) - d.demand v (t+d.lead-1)) 0)
def path (d : Input p) (s : ℝ) (w : p.Omega) :=
  d.stock s w 0 = 0 ∧ ∀ t : ℕ,
    (t < d.lead → d.arrival s w t = 0) ∧
    d.stock s w (t+1) = max (d.stock s w t - d.demand w t) 0 + d.arrival s w (t+1) ∧
    d.arrival s w (t+d.lead) = max (s - forecast d s t w) 0
theorem arrivals {s : ℝ} {w : p.Omega} (h : path d s w) (t : ℕ) : 0 ≤ d.arrival s w t := by
  by_cases early : t < d.lead
  · exact ((h.2 t).1 early).ge
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_lt early)
    rw [Nat.add_comm,(h.2 k).2.2]
    exact le_max_right _ _
theorem available {s : ℝ} {w : p.Omega} (h : path d s w) (t : ℕ) : 0 ≤ d.stock s w t := by
  cases t with
  | zero => exact h.1.ge
  | succ t =>
    rw [(h.2 t).2.1]
    exact add_nonneg (le_max_right _ _) (arrivals h _)
theorem constraints (v : Law d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  change _ ↔ x.target ≥ 0 ∧ d.almostSure (path d x.target)
  constructor
  · rintro ⟨hn,h⟩
    exact ⟨hn,v.mono h (fun _w hw => ⟨hw.1,fun t => ⟨(hw.2 t).1,(hw.2 t).2.2.2⟩⟩)⟩
  · rintro ⟨hn,h⟩
    exact ⟨hn,v.mono h (fun _w hw => ⟨hw.1,fun t =>
      ⟨(hw.2 t).1,available hw t,arrivals hw t,(hw.2 t).2⟩⟩)⟩
theorem window (ok : (model p).accepts d) (f : ℕ → ℝ) (t : ℕ) :
    d.prefixSum (d.lead+t) f - d.prefixSum d.lead f =
    d.prefixSum t (fun u => f (d.lead+u)) := by
  have step := ok.2.2.2.2.2
  induction t with
  | zero => simp [(step _).1]
  | succ t ih =>
    rw [← Nat.add_assoc,(step f).2 (d.lead+t),(step (fun u => f (d.lead+u))).2 t,← ih]
    ring
def period (d : Input p) (s : ℝ) (w : p.Omega) (t : ℕ) :=
  d.holding * max (d.stock s w t-d.demand w t) 0 +
  d.penalty * max (d.demand w t-d.stock s w t) 0
def quoted (d : Input p) (s : ℝ) (t : ℕ) :=
  d.expect (fun w => d.prefixSum t (period d s w) - d.prefixSum d.lead (period d s w)) /
    ((t:ℝ) - (d.lead:ℝ))
theorem average (ok : (model p).accepts d) (v : Law d) (s : ℝ) (t : ℕ) :
    d.expect (fun w => d.prefixSum (t+1) (fun u => period d s w (d.lead+u)) /
      (↑(t+1 : ℕ) : ℝ)) = quoted d s (t+(d.lead+1)) := by
  unfold quoted
  rw [show t+(d.lead+1) = d.lead+(t+1) by omega]
  simp only [window ok,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
  exact v.divide (fun w => d.prefixSum (t+1) (fun u => period d s w (d.lead+u)))
    ((t:ℝ)+1) (by positivity)
theorem objective (ok : (model p).accepts d) (v : Law d) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  change d.limsup (fun t => d.expect (fun w => d.prefixSum (t+1)
    (fun u => period d x.target w (d.lead+u)) / (↑(t+1 : ℕ) : ℝ))) = d.limsup (quoted d x.target)
  rw [v.tail,v.tail]
  simp only [average ok v]
  exact limsup_nat_add _ _
theorem full (d : Input p) (ok : (model p).accepts d) (v : Law d) (y : Plan p) (value : Value p) :
    Reachable (model p) d y value ↔ Reachable (submitted p) d y value := by
  constructor
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints v x).mp h,hy,(objective ok v x).symm.trans hv⟩
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints v x).mpr h,hy,(objective ok v x).trans hv⟩
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ⟨Unit⟩
  let data : Input q := ⟨1,1,1,1,fun _ _ => 1,fun _ _ _ => 0,fun _ _ _ => 0,
    fun _ _ _ _ => 0,fun n f => ∑ k in Finset.range n, f k,fun f => f 1,fun A => A (),fun X => X ()⟩
  let x : Plan q := ⟨0⟩
  refine PlanGraph.refOnly (a := model q) (b := submitted q) data x ?_ ?_ ?_ (h q)
  · norm_num [model,data,q,Finset.sum_range_succ]
  · dsimp only [model,data,q,x]
    norm_num
  · rintro ⟨z,_,hp,hv⟩
    change z = x at hp
    subst z
    dsimp only [submitted,model,data,q,x] at hv
    norm_num [Finset.sum_range_succ] at hv
-- Problem B has an unrestricted time-dependent policy and allows infinite costs.
-- Both classes use the same path recursion and cost functional J.
open scoped NNReal ENNReal
abbrev State (L : ℕ) := ℝ≥0 × (Fin (L-1) → ℝ≥0)
abbrev Policy (L : ℕ) := ℕ → State L → ℝ
def admissible {L : ℕ} (u : Policy L) := ∀ t, Measurable (u t) ∧ ∀ z, 0 ≤ u t z
def fixed {L : ℕ} (g : State L → ℝ) (s : ℝ) : Policy L := fun _ z => max (s-g z) 0
theorem comparison {L : ℕ} (g : State L → ℝ) (hg : Measurable g) (J : Policy L → ℝ≥0∞) :
    sInf {c | ∃ u : Policy L, admissible u ∧ c = J u} ≤
    sInf {c | ∃ s : ℝ, 0 ≤ s ∧ c = J (fixed g s)} := by
  apply sInf_le_sInf
  rintro c ⟨s,_,rfl⟩
  refine ⟨fixed g s,?_,rfl⟩
  intro t
  exact ⟨(measurable_const.sub hg).max measurable_const,fun _ => le_max_right _ _⟩
end
end ReviewWindows
#print axioms ReviewWindows.arrivals
#print axioms ReviewWindows.available
#print axioms ReviewWindows.constraints
#print axioms ReviewWindows.window
#print axioms ReviewWindows.average
#print axioms ReviewWindows.objective
#print axioms ReviewWindows.full
#print axioms ReviewWindows.separation
#print axioms ReviewWindows.comparison
