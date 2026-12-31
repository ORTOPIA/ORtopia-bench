import PlanGraph
import Submission
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Algebra.Order.Compact
import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
namespace CouplingMinimum
open WholeReference PlanGraph Classical
open scoped BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Parameter} {d : Input p} {x : Plan p}
abbrev Point (p : Parameter) := Fin p.nAsset → ℝ
abbrev Mass (p : Parameter) := (Point p → Prop) → ℝ
def joint (d : Input p) (a b : Mass p) : Set p.Coupling :=
  {π | d.jointProbability π ∧ ∀ B, d.borel B →
    d.jointMass π (fun u _ => B u) = a B ∧ d.jointMass π (fun _ v => B v) = b B}
def price (d : Input p) (π : p.Coupling) :=
  d.jointIntegral π (fun u v => d.groundNorm (fun i => u i - v i))
def feasiblePrices (d : Input p) (x : Plan p) (c : ℝ) :=
  ∃ π, (d.jointProbability π ∧
    (∀ B, d.borel B → d.jointIntegral π (fun u _ => if B u then (1:ℝ)/1 else 0/1) = x.mass B) ∧
    (∀ B, d.borel B → d.jointIntegral π (fun _ v => if B v then (1:ℝ)/1 else 0/1) = d.nominal B)) ∧
    c = price d π
def regular (d : Input p) [TopologicalSpace p.Coupling] :=
  ∀ a b, d.probability a → d.finiteFirst a → d.probability b → d.finiteFirst b →
    IsCompact (joint d a b) ∧ ContinuousOn (price d) (joint d a b)
structure Law (d : Input p) : Prop where
  nominal : d.probability d.nominal ∧ d.finiteFirst d.nominal
  product : ∀ a b, d.probability a → d.probability b → (joint d a b).Nonempty
  compact : ∃ τ : TopologicalSpace p.Coupling, @regular p d τ
  indicators : ∀ π, d.jointProbability π → ∀ B, d.borel B →
    d.jointIntegral π (fun u _ => if B u then 1 else 0) = d.jointMass π (fun u _ => B u) ∧
    d.jointIntegral π (fun _ v => if B v then 1 else 0) = d.jointMass π (fun _ v => B v)
  moments : ∃ M : Mass p → ℝ≥0∞,
    (∀ a, d.probability a → (d.finiteFirst a ↔ M a ≠ ⊤)) ∧
    (∀ a b π, π ∈ joint d a b → (d.finiteJointFirst π ↔ M a + M b ≠ ⊤))
  infimum : ∀ S : ℝ → Prop, d.infimum S = sInf {c | S c}
theorem rangeEq (v : Law d) (x : Plan p) :
    {c | feasiblePrices d x c} = price d '' joint d x.mass d.nominal := by
  ext c
  constructor
  · rintro ⟨π,⟨hp,h₁,h₂⟩,rfl⟩
    refine ⟨π,⟨hp,?_⟩,rfl⟩
    intro B hB
    obtain ⟨a,b⟩ := v.indicators π hp B hB
    rw [← a,← b]
    simpa only [div_one] using And.intro (h₁ B hB) (h₂ B hB)
  · rintro ⟨π,⟨hp,h⟩,rfl⟩
    refine ⟨π,⟨hp,?_,?_⟩,rfl⟩
    · intro B hB
      simpa only [div_one] using ((v.indicators π hp B hB).1.trans (h B hB).1)
    · intro B hB
      simpa only [div_one] using ((v.indicators π hp B hB).2.trans (h B hB).2)
theorem finite (v : Law d) (hp : d.probability x.mass) (hm : d.finiteFirst x.mass)
    {π : p.Coupling} (hπ : π ∈ joint d x.mass d.nominal) : d.finiteJointFirst π := by
  obtain ⟨M,first,pair⟩ := v.moments
  exact (pair _ _ _ hπ).mpr (ENNReal.add_ne_top.mpr
    ⟨(first _ hp).mp hm,(first _ v.nominal.1).mp v.nominal.2⟩)
theorem attain (v : Law d) (hp : d.probability x.mass) (hm : d.finiteFirst x.mass) :
    ∃ π ∈ joint d x.mass d.nominal, price d π = d.infimum (feasiblePrices d x) ∧
      ∀ μ ∈ joint d x.mass d.nominal, price d π ≤ price d μ := by
  obtain ⟨τ,reg⟩ := v.compact
  letI : TopologicalSpace p.Coupling := τ
  obtain ⟨comp,cont⟩ := reg x.mass d.nominal hp hm v.nominal.1 v.nominal.2
  obtain ⟨π,hπ,low⟩ := comp.exists_isMinOn (v.product _ _ hp v.nominal.1) cont
  refine ⟨π,hπ,?_,fun μ h => low h⟩
  rw [v.infimum,rangeEq v x]
  have best : IsLeast (price d '' joint d x.mass d.nominal) (price d π) :=
    ⟨⟨π,hπ,rfl⟩,by rintro _ ⟨μ,h,rfl⟩; exact low h⟩
  exact best.csInf_eq.symm
theorem constraints (v : Law d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨⟨hp,hm⟩,π,hπ,_,h,cost⟩
    obtain ⟨μ,_,e,low⟩ := attain v hp hm
    exact ⟨hp,hm,e.symm.le.trans ((low π ⟨hπ,h⟩).trans cost)⟩
  · rintro ⟨hp,hm,cost⟩
    obtain ⟨π,hπ,e,_⟩ := attain v (x := x) hp hm
    exact ⟨⟨hp,hm⟩,π,hπ.1,finite v hp hm hπ,hπ.2,e.le.trans cost⟩
theorem objective (d : Input p) (x : Plan p) : (model p).value d x = (submitted p).value d x := by
  simp only [model,submitted,div_one,zero_sub]
theorem full (d : Input p) (_ok : (model p).accepts d) (v : Law d) (y : Plan p) (value : Value p) :
    Reachable (model p) d y value ↔ Reachable (submitted p) d y value := by
  constructor
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints v x).mp h,hy,(objective d x).symm.trans hv⟩
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints v x).mpr h,hy,(objective d x).trans hv⟩
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ⟨1,Empty⟩
  let data : Input q := ⟨fun _ => 1,fun _ => 0,fun _ _ => 1,1/2,1,
    fun _ => 0,fun _ => True,fun _ => 0,fun _ _ _ => True,fun _ => True,fun _ => True,
    fun _ => True,fun _ => True,fun _ => True,fun _ _ => 0,fun _ _ => 0,fun _ => 0⟩
  let x : Plan q := ⟨fun _ => 0⟩
  refine PlanGraph.candOnly (a := model q) (b := submitted q) data x ?_ ?_ ?_ (h q)
  · refine ⟨?_,?_,fun _ _ => rfl,?_,trivial⟩
    · norm_num [data,q]
    · norm_num [data,q]
    · rintro a ⟨i,hn⟩
      have hi : i = (0:Fin 1) := Subsingleton.elim _ _
      subst i
      simpa [data,q] using mul_self_pos.mpr hn
  · exact ⟨trivial,trivial,zero_le_one⟩
  · rintro ⟨z,⟨_,π,_⟩,_,_⟩
    exact Empty.elim π
end
end CouplingMinimum
#print axioms CouplingMinimum.rangeEq
#print axioms CouplingMinimum.finite
#print axioms CouplingMinimum.attain
#print axioms CouplingMinimum.constraints
#print axioms CouplingMinimum.objective
#print axioms CouplingMinimum.full
#print axioms CouplingMinimum.separation
