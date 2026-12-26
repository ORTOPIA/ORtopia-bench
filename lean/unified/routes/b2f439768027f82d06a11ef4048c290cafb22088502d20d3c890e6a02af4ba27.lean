import Seal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open WholeReference StoppedPrices MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
def visible {p : GParam} (m : ModelJudge.Model (GInput p) (GPlan p) ℝ) :=
  {m with observe := fun d x t a => if t ∈ Icc (0:ℝ) d.horizon then m.observe d x t a else 0}
def stop {p : GParam} (d : Input p) : Policy := fun _ _ => d.upper + 1
variable {p : GParam} {d : Input p}
theorem noneSold (h : legal d) :
    ∀ᵐ w ∂d.law, sales d (stop d) w = [] := by
  filter_upwards [ae_all_iff.mpr (supp d h)] with w hw
  unfold sales
  generalize List.range (visits d w) = l
  induction l with
  | nil => rfl
  | cons k l ih =>
    have no : ¬ d.upper + 1 ≤ (w k).2 := by linarith [hw k]
    simpa only [List.foldl_cons,stop,no,and_false,if_false] using ih
theorem stopOK (h : legal d) :
    (gold p).feasible d (stop d) ∧
    (gold p).value d (stop d) = ∫ _ : Path, penalty d ∂d.law := by
  have a : (fun w => profit d (stop d) w) =ᵐ[d.law] (fun _ => penalty d) := by
    filter_upwards [noneSold h] with w hw
    simp [profit,hw,revenueThrough,salesThrough,penalty]
  haveI : IsProbabilityMeasure d.law := ⟨h.2.2.2.2.1.1⟩
  refine ⟨⟨(integrable_const (penalty d)).congr a.symm,fun _ => measurable_const,?_⟩,
    integral_congr_ae a⟩
  filter_upwards [noneSold h] with w hw
  rw [hw]
  refine ⟨by simpa using h.2.1,fun _ _ => continuousWithinAt_const,fun _ _ => ⟨d.upper+1,?_⟩⟩
  exact tendsto_const_nhds
theorem result (q : GParam) (H : Demand.History) :
    Equivalent (Demand.paper q H) (Demand.original q H) ∧
    ∀ u : Input q, legal u → ∀ s : Set ℝ≥0,
      Reachable (visible (gold q)) u
        ((visible (submitted q)).observe u (soldOut u s))
        ((submitted q).value u (soldOut u s)) := by
  refine ⟨effective q H,?_⟩
  intro u h s
  obtain ⟨hf,he⟩ := stopOK h
  refine ⟨stop u,hf,?_,he⟩
  funext t a
  by_cases ht : t ∈ Icc (0:ℝ) u.horizon
  · simp [visible,gold,model,submitted,soldOut,quote,stop,ht,ht.1]
  · simp [visible,ht]
end R15
end
#check R15.result
#print axioms R15.result
