import Repair
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open Aid CompleteReliefEpigraph PlanGraph
namespace Exact464
variable {p : Parameter}

-- Each endpoint occurrence can be chosen independently. At the lower
-- capacity endpoints select precisely those levels decreasing the bound.
def allResponses (d : Input p) : Prop :=
  ∀ q y, (∀ e l, (d.available e l).lower ≤ y e l) →
    ∀ D U, (∀ t i, 0 ≤ U t i) → response d q y D U

theorem sharp (d : Input p) (hd : supportOK d) : allResponses d ↔ roadOK d := by
  refine ⟨?_,fun h => recourse h⟩
  intro h e
  let q : IL p Bool := fun _ l => if (d.available e l).lower - d.nominal e ≤ 0 then true else false
  let y : EL p ℝ := fun j l => (d.available j l).lower
  obtain ⟨_,_,_,f,_,hf,hc⟩ :=
    h q y (fun _ _ => le_rfl) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => le_rfl)
  have z : 0 ≤ cap d q y e (d.source e) := by
    have val : 0 ≤ ∑ t, d.volume t * f t e :=
      Finset.sum_nonneg (fun t _ => mul_nonneg (hd.2.1 t).1 (hf t e))
    exact val.trans ((hc e).trans (min_le_left _ _))
  unfold cap at z
  refine z.trans (le_of_eq (congrArg (fun a : ℝ => d.nominal e + a) ?_))
  apply Finset.sum_congr rfl
  intro l _
  by_cases a : (d.available e l).lower - d.nominal e ≤ 0
  · simp [q,y,bit,a,min_eq_right a]
    intro bad
    linarith
  · simp [q,y,bit,a,min_eq_left (le_of_not_ge a)]
    intro bad
    linarith

-- Use the full original support. Even impossible roads are passed through,
-- and allResponses tests operational recourse instead of filtering inputs.
def physical (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ :=
  {gold p with feasible := fun d x => (gold p).feasible d x ∧ allResponses d}

def entry (p : Parameter) := {original p with accepts := supportOK}

theorem inherited (d : Input p) (h : roadOK d) (x : Plan p) :
    (physical p).feasible d x ↔ (gold p).feasible d x :=
  ⟨fun b => b.1, fun b => ⟨b,recourse h⟩⟩

theorem result (p : Parameter) : Equivalent (physical p) (entry p) := by
  apply equivalentOfTransfers
  · rfl
  · intro d hd x hx
    exact ⟨x,(same hd ((sharp d hd).mp hx.2) x).mp hx.1,rfl,rfl⟩
  · intro d hd x hx
    exact ⟨x,⟨(same hd hx.2.1 x).mpr hx,hx.2.2.1⟩,rfl,rfl⟩
end Exact464
end
#check Exact464.sharp
#check Exact464.inherited
#check Exact464.result
#print axioms Exact464.sharp
#print axioms Exact464.inherited
#print axioms Exact464.result
