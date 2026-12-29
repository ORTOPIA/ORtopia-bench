import Fragment
import Source
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Rail151
noncomputable section
open WholeReference FiniteP0151
open scoped BigOperators Classical
set_option maxRecDepth 4500
set_option autoImplicit false

-- All axes have one label (arrival periods start at zero), except for the
-- genuinely empty OD demand axis. The single train owns the unique segment.
def axes : Axes := ⟨{0}, {0}, {0}, {0}, {0}, {0}, ∅⟩
abbrev One := ↥({0} : Finset ℤ)
def u : One := ⟨0, Finset.mem_singleton_self 0⟩

theorem sum₁ (f : One → ℝ) : ∑ i, f i = f u := by
  have ht : (Finset.univ : Finset One) = {u} := by
    ext x
    have hx : x = u := Subtype.ext (Finset.mem_singleton.mp x.property)
    rw [Finset.mem_singleton]
    exact ⟨fun _ => hx, fun _ => Finset.mem_univ _⟩
  rw [ht, Finset.sum_singleton]

theorem noQ (i : ↥axes.a6) : False := Finset.not_mem_empty _ i.property

-- Bind each input to the reference instance. Inventory has natural units
-- in the manuscript; the exact cast to reference units is checked below.
def data : Data axes where
  c0 := fun _ => {u}
  v0 := fun _ => p151Input.size 0
  v1 := fun _ _ _ => p151Input.duration 0 0 0
  v2 := p151Input.horizon
  v3 := p151Input.headway
  v4 := p151Input.bigM
  v5 := fun _ _ => 1
  v6 := fun _ => 0
  v7 := p151Input.decouple
  v8 := p151Input.turnaround
  v9 := p151Input.couple
  v10 := p151Input.dwell
  v11 := p151Input.stockPerCar
  v12 := p151Input.periodLength
  v13 := fun q => (noQ q).elim
  v14 := fun q => (noQ q).elim
  v15 := fun q => (noQ q).elim
  v16 := fun _ _ => 1
  v17 := fun _ _ _ => 1
  v18 := fun _ _ _ => 0
  v19 := fun _ _ => 1
  v20 := fun _ _ => 1
  v21 := fun _ _ _ => 0
  v22 := fun _ _ _ _ => 0
  v23 := fun _ _ => 0
  v24 := fun _ q => (noQ q).elim
  v25 := fun _ _ q => (noQ q).elim
  v26 := fun _ q => (noQ q).elim

theorem stock : (data.v6 u : ℝ) = p151Input.inventory 0 := by norm_num [data,p151Input]

theorem domain : (realModel axes).accepts data := by
  change (inputs data ∧ defined data)
  refine ⟨?_, trivial⟩
  unfold inputs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨⟨1,rfl⟩,by norm_num [data,p151Input]⟩
  · exact ⟨⟨2,rfl⟩, by norm_num [data,p151Input]⟩
  · intro j
    exact ⟨⟨0,rfl⟩,by norm_num [data]⟩
  · intro i j _ k
    norm_num [data,p151Input]
  · intro q
    exact (noQ q).elim
  · intro i
    exact ⟨fun _ => Or.inr rfl, sum₁ (fun _ => 1)⟩
  · exact fun _ _ => Or.inr rfl
  · exact fun _ _ _ => ⟨Or.inr rfl,Or.inr rfl⟩
  · exact fun _ _ _ _ => Or.inr rfl
  · exact fun _ _ _ _ _ => Or.inl rfl
  · exact fun _ _ _ => Or.inl rfl
  · exact fun _ _ => rfl
  · exact fun _ _ _ _ _ _ => Or.inl rfl
  · intro q
    exact (noQ q).elim
  · intro q
    exact (noQ q).elim
  · intro q
    exact (noQ q).elim
  · intro _ q
    exact (noQ q).elim
  · intro _ _ q
    exact (noQ q).elim
  · exact fun _ _ => Or.inl rfl
  · intro k
    simp [data]
  · intro k e _
    exact sum₁ (fun _ => 1)
  · intro k i
    simp [data]

-- Extract the exact inventory bound from the full generated conjunction.
-- Every feasible raw lift would require a unit-sized train with no stock.
theorem empty (x : FiniteP0151.Decision axes) : ¬ FiniteP0151.feasible data x := by
  intro hx
  have choose := hx.2.1 u
  have size := hx.2.2.1 u
  have unavailable := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u u (show data.v23 u u ≠ 1 from zero_ne_one)
  have returned := (hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u u u).2.2.1
  have inv := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u u rfl
  erw [sum₁] at choose size
  erw [sum₁, sum₁, sum₁, sum₁] at inv
  rw [choose] at size
  have outNonneg : (0 : ℝ) ≤ (x.v38 u u u : ℝ) := Nat.cast_nonneg _
  norm_num [data,p151Input] at size inv
  rw [size, Nat.cast_one] at inv
  rw [unavailable] at returned
  exact (not_le_of_lt zero_lt_one) (le_trans inv (sub_nonpos.mpr (le_trans returned outNonneg)))

-- This is the exact pullback to a single input, not a restriction of
-- admissible decisions or values. Every model keeps its own raw decisions.
def gold : ModelJudge.Model Unit (Plan p151Param) ℝ where
  Raw := fun _ => (model p151Param).Raw p151Input
  accepts := fun _ => (model p151Param).accepts p151Input
  feasible := fun _ => (model p151Param).feasible p151Input
  observe := fun _ => (model p151Param).observe p151Input
  value := fun _ => (model p151Param).value p151Input
  sense := (model p151Param).sense

def observe (x : FiniteP0151.Decision axes) : Plan p151Param where
  consist := fun _ => 0
  start := fun _ _ => x.v30 u u
  boarded := fun h => Fin.elim0 h

def submission (π : FiniteP0151.Decision axes → Plan p151Param) :
    ModelJudge.Model Unit (Plan p151Param) ℝ where
  Raw := fun _ => (realModel axes).Raw data
  accepts := fun _ => (realModel axes).accepts data
  feasible := fun _ => (realModel axes).feasible data
  observe := fun _ => π
  value := fun _ => (realModel axes).value data
  sense := (realModel axes).sense

theorem everyProjection (π : FiniteP0151.Decision axes → Plan p151Param) :
    ¬ PlanGraph.Strict.AllFeasible gold (submission π) := by
  intro h
  have eq := PlanGraph.Strict.allFeasible_iff.mp h
  have missing := (eq.2 () p151Legal p151Plan 0).mp p151Reachable
  obtain ⟨x,hx,_,_⟩ := missing
  exact empty x hx

end
end Rail151

theorem strictResult : ¬ PlanGraph.Strict.AllFeasible Rail151.gold
    (Rail151.submission Rail151.observe) := Rail151.everyProjection _

#print axioms Rail151.domain
#print axioms Rail151.stock
#print axioms Rail151.everyProjection
#print axioms strictResult
