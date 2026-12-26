import Proof
noncomputable section
namespace Exact322
set_option autoImplicit false
open WholeReference
open scoped BigOperators
open Classical
attribute [local instance] Classical.propDecidable
-- The text and transport_boundary say a road from a site to itself
-- cannot carry goods or patients. vehicle_boundary still allows traversals
-- of any listed road. No zero restriction is imposed on such traversals.
def documented (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {WholeReference.model p with
    accepts := fun _ => True
    feasible := fun d x => WholeReference.feasible d x ∧
      ∀ i, x.evacuated i i = 0 ∧ ∀ a, x.delivered a i i = 0}

theorem unchanged (p : GParam) (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    ((gold p).feasible d x ↔ (documented p).feasible d x) ∧
    (gold p).value d x = (documented p).value d x := by
  refine ⟨⟨?_,fun h => h.1⟩,rfl⟩
  intro hx
  exact ⟨hx,fun i => ⟨(hx.2.1 i i (hd i)).1,(hx.2.1 i i (hd i)).2.1⟩⟩

theorem result : ∀ p, PlanGraph.Equivalent (documented p) (submitted p) := by
  intro p
  have both (d : GInput p) (x : GPlan p) :
      (documented p).feasible d x ↔ (submitted p).feasible d x := by
    have limit (v : Vehicle p) :
        ((∑ i, if i ∈ d.sources ∨ i ∈ d.hospitals then ∑ j, x.traversals v i j else 0 : ℕ) : ℝ) =
        ∑ i ∈ d.sources ∪ d.hospitals, ∑ j, (x.traversals v i j : ℝ) := by
      simp only [← Finset.mem_union, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter,Nat.cast_sum]
    have maxZero (a : ℝ) : max 0 a = max a 0 := max_comm _ _
    simp only [documented,WholeReference.model,feasible,submitted,ge_iff_le,restricted,
      limit,netGoods,netPatients,neg_sub,filtered322,maxZero,Nat.cast_sum]
    constructor
    · rintro ⟨⟨non,void,un,miss,bal,src,hosp,stock,total,cap,cons,dep⟩,self⟩
      exact ⟨⟨non,fun a i => ⟨(un a i).1,(un a i).2.1⟩,miss,fun a i => (un a i).2.2⟩,
        fun i j h => by
          rcases h with h | rfl
          · have e : d.arc i j = false := by cases eq : d.arc i j; rfl; exact (h eq).elim
            exact ⟨(void i j e).1,(void i j e).2.1⟩
          · exact self i,
        fun i j v h => (void i j (by cases eq : d.arc i j; rfl; exact (h eq).elim)).2.2 v,
        fun a i h => (bal i h).1 a, fun i h => (bal i h).2,fun a i h => src i h a,
        fun a => (stock a).2,hosp,fun a => (stock a).1,total,
        fun i j h => (cap i j h).1,fun i j h => (cap i j h).2,
        fun i v h => cons v i h,dep⟩
    · rintro ⟨⟨non,un,miss,left⟩,void,road,need,casualties,src,supply,hosp,stock,total,fc,pc,cons,dep⟩
      exact ⟨⟨non,fun i j h => ⟨(void i j (Or.inl (by simp [h]))).1,(void i j (Or.inl (by simp [h]))).2,fun v => road i j v (by simp [h])⟩,
        fun a i => ⟨(un a i).1,(un a i).2,left a i⟩,miss,
        fun i h => ⟨fun a => need a i h,casualties i h⟩,fun i h a => src a i h,hosp,
        fun a => ⟨stock a,supply a⟩,total,fun i j h => ⟨fc i j h,pc i j h⟩,
        fun v i h => cons i v h,dep⟩,fun i => void i i (Or.inr rfl)⟩
  have val (d : GInput p) (x : GPlan p) (h : (documented p).feasible d x) :
      (documented p).value d x = (submitted p).value d x := by
    dsimp only [documented,WholeReference.model,submitted]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    cases e : d.arc i j
    · simp [show ∀ v, x.traversals v i j = 0 from (h.1.2.1 i j e).2.2]
    · simp
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x hx => ⟨x,(both d x).mp hx,rfl,(val d x hx).symm⟩
  · intro d _ x hx
    have h := (both d x).mpr hx
    exact ⟨x,h,rfl,val d x h⟩
end Exact322
end
#check Exact322.result
#check Exact322.unchanged
#print axioms Exact322.result
#print axioms Exact322.unchanged
