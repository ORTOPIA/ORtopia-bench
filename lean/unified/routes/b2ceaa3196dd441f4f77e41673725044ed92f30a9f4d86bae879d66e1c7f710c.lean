import Proof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace R14
open WaitAndRouting Journey
abbrev p : Parameter := ⟨0,1,1⟩
def d : Input p := ⟨0,∅,1,1,fun _ _ => 0,fun _ => 1,fun _ => [],∅⟩
def stay : Plan p := fun _ _ => ⟨∅,0⟩
theorem admission : (WholeReference.model p).accepts d := by
  refine ⟨by decide,by norm_num [d,p],⟨1,by decide,by norm_num [d]⟩,fun i => rfl,?_,?_,?_,?_,?_⟩
  · intro i j h
    exact (h (by apply Fin.ext; have a := i.isLt; have b := j.isLt; change i.val < 1 at a; change j.val < 1 at b; omega)).elim
  · intro pattern
    simp [d,p,O]
  · exact ⟨[],by simp,by simp [d],by norm_num [travel,d]⟩
  · simp [d,p,O]
  · intro _
    simp [d]
theorem admissiblePlan : (WholeReference.model p).feasible d stay := by
  intro i
  change policyOK d i stay 1 0 (initial d)
  rw [policyOK]
  refine ⟨?_,Or.inl ?_⟩
  · simp [ok,stay,initial,d,route]
    exact ⟨[],by simp,by simp,by simp [travel,d]⟩
  · simp [stopped,initial,d,stay]
theorem terminal : ¬∃ m, Valid d stay m := by
  rintro ⟨m,ok⟩
  have hm:=ok (0:Fin 1)
  have t := (hm.2.2.1 1 hm.1).2.2.2.2
  obtain ⟨n,r,_,_,_,ht⟩ := t
  have nn : (0:ℝ) ≤ (∑ i : Fin n, d.drive (r i.val) (r (i.val+1))) :=
    Finset.sum_nonneg fun _ _ => le_rfl
  have bad:=nn.trans ht
  norm_num [Run,Advance,after,initial,d,stay] at bad
theorem different : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro ges
  obtain ⟨⟨a,m⟩,hf,ha,_⟩ := ((effective p).2 d (public d admission) stay _).mpr
    (((ges p).2 d admission stay _).mp ⟨stay,admissiblePlan,rfl,rfl⟩)
  change a = stay at ha
  subst a
  exact terminal ⟨m,hf⟩
theorem separation : (WholeReference.model p).accepts d ∧
    (∃ x,(WholeReference.model p).feasible d x) ∧ ¬∃ y,(submitted p).feasible d y := by
  refine ⟨admission,⟨stay,admissiblePlan⟩,?_⟩
  rintro ⟨⟨a,w,m⟩,hy⟩
  have hm := (back d a w m hy).1 (0 : Fin 1)
  obtain ⟨n,r,_,_,_,ht⟩ := (hm.2.2.1 1 hm.1).2.2.2.2
  have nn : (0:ℝ) ≤ (∑ i : Fin n, d.drive (r i.val) (r (i.val+1))) :=
    Finset.sum_nonneg fun _ _ => le_rfl
  have bad := nn.trans ht
  have loc (k : ℕ) (s : State p) : (a k s).dest = 0 := by
    apply Fin.ext
    have b := (a k s).dest.isLt
    change (a k s).dest.val < 1 at b
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ b)
  norm_num [Run,Advance,after,initial,d,loc] at bad
#print axioms R14.separation
#check R14.separation
end R14
end
#print axioms R14.different
#check R14.different

