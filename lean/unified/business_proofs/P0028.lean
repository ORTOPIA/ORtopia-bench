import Repair
set_option autoImplicit false
namespace Business0028
-- Time values, reliability values and durations are nonnegative.
theorem allPairs (p : GParam) :
    PlanGraph.Strict.AllFeasible (R15.corrected p) (submitted p) :=
  PlanGraph.Strict.allFeasible_iff.mpr (R15.compared32 p)
end Business0028
#print axioms Business0028.allPairs
#print axioms Domain36.graph

-- BUSINESS EXTENSION
set_option maxHeartbeats 2400000
set_option maxRecDepth 6600
noncomputable section
namespace Business0028
open WholeReference Freight Classical
open private priceSwitch from Proof
open scoped BigOperators
variable {p : GParam}
def nonnegativeCost (d : Input p) (x : Plan p) : Prop :=
  ∀ k l, 0 ≤ d.timeValue k * (d.travel k l + Freight.total d k l (used d x)) +
    d.reliabilityValue k * d.unreliable k l
theorem liftPlan (d : Input p) (hd : (gold p).accepts d) 
    (x : Plan p) (hx : (gold p).feasible d x) (pos : nonnegativeCost d x) :
    (submitted p).feasible d (x,best d) := by
  have route (k : K p) (l : L k) :=
    (routes d hd x (best d) (found d hd) k l).mpr (hx.2.2.1 k l)
  refine ⟨found d hd,fun a => ⟨(hx.1 a).1,used_nonneg d x a⟩,
    fun k l => ⟨total_nonneg d x k l,pos k l⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k
    by_cases hc : p.competitor k = true
    · rw [if_pos hc]
      exact (hx.2.1 k).1
    · rw [if_neg hc]
      have h := (hx.2.1 k).1
      rw [((hx.2.1 k).2.2.2.2.2.2.2 (Bool.eq_false_iff.mpr hc)).2] at h
      exact h
  · intro a
    refine ⟨?_,(hx.1 a).2⟩
    apply Finset.sum_nonneg
    intro k _
    apply Finset.sum_nonneg
    intro l _
    split
    · exact (route k l).1
    · exact le_rfl
  · intro k
    obtain ⟨_,a,b,c,m,e,_,_⟩ := hx.2.1 k
    exact ⟨m,e,a,b,(priceSwitch _ _ (x.outsideChosen k) m e).mp c⟩
  · intro k
    obtain ⟨_,_,_,_,m,_,a,b⟩ := hx.2.1 k
    constructor
    · intro hc
      obtain ⟨u,n,v,t⟩ := a hc
      exact ⟨u,n,v,(priceSwitch _ _ (x.rivalChosen k) m u).mp t⟩
    · intro hc
      obtain ⟨f,v⟩ := b (Bool.eq_false_iff.mpr hc)
      exact ⟨by simp [f],v⟩
  · intro k l
    obtain ⟨a,b,c,e,f,g,_⟩ := route k l
    exact ⟨c,e,a,b,f,g⟩
  · exact fun k l => (route k l).2.2.2.2.2.2
  · intro k l a i
    have h := hx.2.2.2 k l a i
    constructor
    · intro yes
      have hy : a ∈ d.path k l ∧ d.truck a = false :=
        ⟨yes.2,Bool.eq_false_iff.mpr yes.1⟩
      rw [if_pos hy] at h
      obtain ⟨nonneg,v,b,c⟩ := h
      refine ⟨nonneg,?_,v,b,c⟩
      have hbit : bit (x.chooseFreq a i) ≤ 1 := by unfold bit; split <;> norm_num
      exact b.trans (mul_le_of_le_one_right (le_of_lt (hd.2 k).2.2.1) hbit)
    · intro no
      have hn : ¬(a ∈ d.path k l ∧ d.truck a = false) :=
        fun hg => no ⟨by simp [hg.2],hg.1⟩
      rw [if_neg hn] at h
      exact h

-- No separate sign tests on the components or on a zero-wait baseline.
theorem exactCriterion (d : Input p) (hd : (gold p).accepts d) (x : Plan p) (v : ℝ) :
    PlanGraph.Reachable (submitted p) d x v ↔
      PlanGraph.Reachable (gold p) d x v ∧ nonnegativeCost d x := by
  constructor
  · rintro ⟨z,hz,rfl,rfl⟩
    exact ⟨⟨z.1,Freight.reverse d hd z hz,rfl,(costProof p d z hz).1⟩,fun k l => (hz.2.2.1 k l).2⟩
  · rintro ⟨⟨y,hy,rfl,rfl⟩,pos⟩
    have hz := liftPlan d hd y hy pos
    exact ⟨(y,best d),hz,rfl,(costProof p d _ hz).1.symm⟩
end Business0028
end
#print axioms Business0028.exactCriterion
#print axioms R14separation
