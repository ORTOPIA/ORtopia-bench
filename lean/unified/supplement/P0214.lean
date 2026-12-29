import Submission
import PlanGraph
set_option linter.unusedVariables false
set_option maxRecDepth 3600
open WholeReference Classical
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem gap {n : Nat} (f : Fin n → Prop) [DecidablePred f] :
    (∑ i, if f i then (1:ℝ) else 0) ≤ (n:ℝ)-1 ↔ ∃ i, ¬ f i := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,le_sub_iff_add_le]
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.cast_le]
  constructor
  · intro h
    by_contra hn
    have h' : ∀ i, f i := fun i => by_contra (fun he => hn ⟨i,he⟩)
    simp [h'] at h
  · rintro ⟨i,hi⟩
    have hs : Finset.univ.filter f ⊂ Finset.univ :=
      ⟨Finset.filter_subset _ _,fun he => hi (Finset.mem_filter.mp (he (Finset.mem_univ i))).2⟩
    have hc := Finset.card_lt_card hs
    rw [Finset.card_univ,Fintype.card_fin] at hc
    exact hc

theorem selected {n : Nat} (f : Fin n → Prop) [DecidablePred f] (c : Fin n) :
    (∑ k, if f k then (if c = k then (1:ℝ) else 0) else 0) = if f c then 1 else 0 := by
  rw [Finset.sum_eq_single c]
  · simp
  · intro k _ h
    simp [Ne.symm h]
  · simp

theorem agree (p : Parameter) (d : Input p) (x : Plan p) :
    (WholeReference.model p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [model,feasible,submitted,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,selected,gap,ge_iff_le]
  constructor
  · rintro ⟨hbad,hcut,hl,hc⟩
    refine ⟨?_,fun _ => trivial,hl,?_,?_,hc⟩
    · intro i j
      split <;> simp
    · intro z hz
      by_contra hn
      have he : x.schedule = z := funext fun i => by_contra (fun hh => hn ⟨i,hh⟩)
      exact hbad (he.symm ▸ hz)
    · intro j
      obtain ⟨i,hi⟩ := hcut j
      use i
      cases h : d.extended j <;> simp [h] at hi ⊢ <;> exact hi
  · rintro ⟨_,_,hl,hbad,hcut,hc⟩
    refine ⟨?_,?_,hl,hc⟩
    · intro hz
      obtain ⟨i,hi⟩ := hbad x.schedule hz
      exact hi rfl
    · intro j
      obtain ⟨i,hi⟩ := hcut j
      use i
      cases h : d.extended j <;> simp [h] at hi ⊢ <;> exact hi

theorem values (p : Parameter) (d : Input p) (x : Plan p) :
    (WholeReference.model p).value d x = (submitted p).value d x := by
  simp [model,submitted,mul_ite]


theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := WholeReference.model p)
    (b := submitted p) rfl ?_ ?_
  · intro d _ x h
    exact ⟨x,(agree p d x).mp h,rfl,(values p d x).symm⟩
  · intro d _ x h
    exact ⟨x,(agree p d x).mpr h,rfl,values p d x⟩

#print axioms verified
