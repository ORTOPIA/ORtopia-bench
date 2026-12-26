import PlanGraph
import InterfaceTest
import Mathlib.Tactic.NormNum
open WholeReference Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxRecDepth 7000
namespace CheckKitchen
variable {p : Parameter}
theorem cardinal (s : State p) (d : Input p) (x : Schedule p) (v : Vehicle p) (t : Nat) :
    (s.pending.filter (fun i => carries x i v t)).card ≤ d.capacity ↔
      (∑ i ∈ s.pending, bit (carries x i v t)) ≤ (d.capacity : ℝ) := by
  simp only [bit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
theorem compare (d : Input p) (s : State p) (x : Schedule p) (w : Witness p) (a : Prop) :
    (kitchen d s x w ∧ fleet d s x w a) ↔ Manuscript.plan d s x w a := by
  simp only [kitchen, fleet, Manuscript.plan, cardinal, ge_iff_le]
  constructor
  · rintro ⟨⟨some,row,lock,uniq,busy,seq⟩,trips,once,arrival,order,adj⟩
    refine ⟨?_,?_,lock,?_,?_,once,arrival,order,?_⟩
    · intro i
      rw [← some]
      cases x.job i <;> simp
      rename_i z
      exact ⟨z.1,z.2,rfl⟩
    · intro i c b g
      obtain ⟨f,h,t,r,ready,fresh⟩ := row i c b g
      refine ⟨f,h,t,r,?_,ready,fresh⟩
      intro j u q
      exact ⟨fun e => uniq i j c u (e ▸ g) q,busy i j c b u g q⟩
    · intro c i hi team t b ht hb lt
      have e := seq c i hi team t b ht hb lt
      simp only [bit,mul_ite,mul_one,mul_zero] 
      split <;> rename_i g <;> simpa [g] using e
    · intro v
      obtain ⟨h,o,m⟩ := trips v
      refine ⟨h,o,?_⟩
      intro r hr
      obtain ⟨u,e,q,b,c⟩ := m r hr
      exact ⟨e,u,q,b,c⟩
    · exact fun i hi j hj ne t ht => adj t ht i hi j hj ne
  · rintro ⟨some,row,lock,seq,trips,once,arrival,order,adj⟩
    refine ⟨⟨?_,?_,lock,?_,?_,?_⟩,?_,once,arrival,order,?_⟩
    · intro i
      rw [some]
      cases x.job i <;> simp
      rename_i z
      exact ⟨z.1,z.2,rfl⟩
    · intro i c b h
      obtain ⟨f,g,t,r,_,e,k⟩ := row i c b h
      exact ⟨f,g,t,r,e,k⟩
    · exact fun i j c t a1 a2 => ((row i c t a1).2.2.2.2.1 j t a2).1 rfl
    · exact fun i j c t u a1 a2 => ((row i c t a1).2.2.2.2.1 j u a2).2
    · intro c i hi team t b ht hb lt
      have e := seq c i hi team t b ht hb lt
      split <;> rename_i g <;> simpa [bit,mul_ite,g] using e
    · intro v
      obtain ⟨h,o,m⟩ := trips v
      refine ⟨h,o,?_⟩
      intro r hr
      obtain ⟨u,e,q,b,c⟩ := m r hr
      exact ⟨e,u,q,b,c⟩
    · exact fun t ht i hi j hj ne => adj i hi j hj ne t ht
theorem both (p : Parameter) (d : Input p) (π : Plan p) :
    (model p).feasible d π ↔ (submitted p).feasible d π := by
  simp only [model, submitted, feasible, compare, finalIndex]
  <;> rfl
end CheckKitchen

theorem wholeVerified : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨x,(CheckKitchen.both p d x).mp h,rfl,(objective d x).symm⟩
  · intro d _ x h
    exact ⟨x,(CheckKitchen.both p d x).mpr h,rfl,objective d x⟩
#print axioms wholeVerified
