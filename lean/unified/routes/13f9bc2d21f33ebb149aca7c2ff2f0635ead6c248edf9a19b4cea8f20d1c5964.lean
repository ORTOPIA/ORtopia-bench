import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open WholeReference
open scoped BigOperators
namespace Market
set_option maxHeartbeats 3500000
variable {p : GParam}
def pack (d : GInput p) (x : Decision p) : (submitted p).Raw d :=
  (x.toPlan,x.capacityDual,x.bidSurplus,x.offerSurplus,x.genSurplus,
    x.consumerSurplus,x.reserveSurplus,x.facetDual,x.balanceDual)
def clean (d : GInput p) (x : Decision p) : Decision p :=
 {x with genSurplus := fun g => if d.slow g then x.genSurplus g else 0}
theorem region (d : GInput p) (x : Decision p) (z : Zone p) :
  net d x z =
    (∑ g, if d.slow g then (if d.zone (d.genNode g) = z then d.minPower g*bit (x.parent g) else 0) else 0) +
    (∑ g, if d.zone (d.genNode g) = z then forGen d g (fun i => d.bidVolume i * x.production i) else 0) -
    ∑ c, if d.zone (d.consumerNode c) = z then d.demand c * (1-x.demandResponse c) else 0 := by
  unfold net
  congr 2
  · apply Finset.sum_congr rfl
    intro g _
    by_cases h : d.slow g=true <;> simp [h]
  · unfold forGen
    have distribute (P : Prop) [Decidable P] (f : Bid p → ℝ) :
        (if P then ∑ i, f i else 0) = ∑ i, if P then f i else 0 := by
      by_cases h : P <;> simp [h]
    simp only [distribute]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
    apply Finset.sum_congr rfl
    intro i _
    symm
    rw [Finset.sum_eq_single (d.owner i)]
    · simp
    · intro b _ ne
      simp [Ne.symm ne]
    · simp
theorem billed (d : GInput p) (x : Decision p) :
    (∑ c, x.price (d.zone (d.consumerNode c))*d.demand c) =
    (∑ z, x.price z * ∑ c, if d.zone (d.consumerNode c)=z then d.demand c else 0) := by
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp
theorem cap (b : Bool) : bit b ≤ 1 := by cases b <;> norm_num [bit]
theorem zero (b : Bool) : bit b = 0 ↔ b = false := by cases b <;> norm_num [bit]
theorem along (d : GInput p) (x : Decision p) (h : feasible d x) :
   (submitted p).feasible d (pack d x) := by
  obtain ⟨gen,bid,dem,req,nz,bal,facet,cost⟩ := h
  unfold pricingSupport at cost
  rw [billed] at cost
  refine ⟨?_,?_,?_,?_,?_,⟨fun c => ⟨(dem c).1,(dem c).2.1⟩,?_⟩,
    ⟨bal,fun f => (facet f).2⟩,fun i => (bid i).2.2,
    fun g => ⟨(gen g).2.2.1,(gen g).2.1,(gen g).2.2.2.2.1⟩,?_,
    fun c => (dem c).2.2,fun r => ⟨(req r).2.2.1,(req r).2.2.2.1,(req r).2.2.2.2.2⟩,
    ⟨fun f => (facet f).1,fun z => (nz z).2⟩,cost⟩
  · intro i
    have b := (bid i).2.1
    refine ⟨⟨(bid i).1,le_trans b ?_⟩,?_⟩
    · split
      · exact cap _
      · exact le_rfl
    · intro h
      rw [if_pos h] at b
      exact b
  · intro g
    have h := (gen g).2.2.2.2.2
    dsimp only [pack]
    by_cases e : d.slow g = true
    · rw [if_pos e] at h ⊢
      exact ⟨⟨(gen g).1,le_trans h.1 (cap _)⟩,h.1⟩
    · rw [if_neg e] at h ⊢
      exact ⟨⟨(gen g).1,h.2.1⟩,(zero _).mpr h.1⟩
  · intro g e
    have h := (gen g).2.2.2.2.2
    rw [if_pos e] at h
    rw [add_assoc]
    exact h.2.1
  · intro g e
    have h := (gen g).2.2.2.2.2
    rw [if_neg e] at h
    exact h.2.2
  · intro r
    exact ⟨⟨(req r).1,(req r).2.1⟩,(req r).2.2.2.2.1⟩
  · exact fun z => (nz z).1.trans (region d x z)
  · intro g e
    have h := (gen g).2.2.2.2.2
    rw [if_pos e] at h
    exact ⟨(gen g).2.2.2.1,h.2.2⟩
theorem back (d : GInput p) (x : Decision p) (h : (submitted p).feasible d (pack d x)) :
    feasible d (clean d x) := by
  dsimp only [submitted,pack] at h
  obtain ⟨bid,res,slow,fast,req,⟨dem,nz⟩,⟨bal,lim⟩,bs,rs,gs,cs,ss,⟨du,price⟩,bill⟩ := h
  refine ⟨?_,?_,fun c => ⟨(dem c).1,(dem c).2,cs c⟩,?_,
    fun z => ⟨(nz z).trans (region d x z).symm,price z⟩,bal,
    fun f => ⟨du f,lim f⟩,?_⟩
  · intro g
    dsimp only [genOk,clean]
    obtain ⟨u,v,w⟩ := rs g
    refine ⟨(res g).1.1,v,u,?_,w,?_⟩
    · split
      · rename_i e;exact (gs g e).1
      · exact le_rfl
    · have r := (res g).2
      by_cases e : d.slow g=true
      · rw [if_pos e] at r
        simp only [e,if_true]
        refine ⟨r,?_,(gs g e).2⟩
        rw [← add_assoc]
        exact slow g e
      · rw [if_neg e] at r ⊢
        exact ⟨(zero _).mp r,(res g).1.2,fast g e⟩
  · intro i
    refine ⟨(bid i).1.1,?_,bs i⟩
    split
    · exact (bid i).2 (by assumption)
    · exact (bid i).1.2
  · intro r
    exact ⟨(req r).1.1,(req r).1.2,(ss r).1,(ss r).2.1,(req r).2,(ss r).2.2⟩
  · dsimp only [pricingSupport,clean]
    rw [billed]
    have twice (b : Bool) (u : ℝ) : (if b then (if b then u else 0) else 0) = if b then u else 0 := by
      cases b <;> rfl
    simp only [clean,twice]
    exact bill
end Market
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x h => ⟨Market.pack d x,Market.along d x h,rfl,rfl⟩
  · rintro d _ ⟨x,a,b,c,f,u,v,w,z⟩ h
    let y : Decision p := ⟨x,f,b,c,a,u,v,w,z⟩
    exact ⟨Market.clean d y,Market.back d y h,rfl,rfl⟩
end
#print axioms Market.region
#print axioms Market.billed
#print axioms Market.along
#print axioms Market.back
#print axioms fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check Market.region
#check Market.billed
#check Market.along
#check Market.back
#check fullClaim
