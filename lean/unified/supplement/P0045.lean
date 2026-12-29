import Predicates
import PlanGraph
set_option linter.unusedVariables false
set_option maxRecDepth 3600
open WholeReference Classical
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem memberSum {p : Parameter} (d : Input p) (g : Fin p.groups)
    (f : Fin p.people → ℝ) :
    (∑ i, (if ∃ k, d.member g k = i then (1:ℝ) else 0) * f i) =
    ∑ k, f (d.member g k) := by
  simp only [ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter]
  have imageEq : Finset.univ.filter (fun i => ∃ k, d.member g k = i) =
      Finset.univ.image (d.member g) := by ext i; simp
  rw [imageEq, Finset.sum_image]
  exact fun k _ l _ h => d.noRepeat g k l h

theorem avg (a b : ℝ) : 1 / b * a = a / b := by
  rw [div_mul_eq_mul_div, one_mul]

theorem agree (p : Parameter) (d : Input p) (x : Plan p) :
    (WholeReference.model p).feasible d x ↔ (submitted p).feasible d x := by
  change (gradingModel p).feasible d x ↔ actual_constraint p d x
  rw [cover_constraint]
  have contact (g : Fin p.groups) (a : Fin p.actions) :
      (∑ i, (if ∃ k, d.member g k = i then (1:ℝ) else 0) * x i a) =
      P0045.contact d x g a := by
    rw [P0045.contact, personSum]
    exact memberSum (p:=p) d g (fun i => x i a)
  have resource (g : Fin p.groups) :
      (∑ i, (if ∃ k, d.member g k = i then (1:ℝ) else 0) * (∑ a, d.resource i a * x i a)) =
      P0045.resource d x g := by
    simp only [P0045.resource,personSum]
    exact memberSum (p:=p) d g (fun i => ∑ a, d.resource i a * x i a)
  have effect (g : Fin p.groups) :
      (∑ i, (if ∃ k, d.member g k = i then (1:ℝ) else 0) * (∑ a, d.effect i a * x i a)) =
      P0045.effect d x g := by
    simp only [P0045.effect,personSum]
    exact memberSum (p:=p) d g (fun i => ∑ a, d.effect i a * x i a)
  have g2 : gold2 p d x ↔ sub3 p d x ∧ sub4 p d x := by
    simp only [gold2,sub3,sub4,contact,ge_iff_le,forall_and]
  have g3 : gold3 p d x ↔ sub5 p d x ∧ sub6 p d x := by
    simp only [gold3,sub5,sub6,resource,ge_iff_le,forall_and]
  have g4 : gold4 p d x ↔ sub8 p d x := by
    simp only [gold4,sub8,contact,avg,personCard,ne_eq]
  have g5 : gold5 p d x ↔ sub9 p d x := by
    simp only [gold5,sub9,effect,avg,personCard,ne_eq]
  have g6 : gold6 p d x ↔ sub7 p d x := by
    simp only [gold6,sub7,personSum]
  have g7 : gold7 p d x ↔ sub1 p d x ∧ sub2 p d x := by
    simp only [gold7,sub1,sub2,ge_iff_le,forall_and]
  unfold actual_constraint
  rw [g2,g3,g4,g5,g6,g7]
  exact ⟨fun ⟨⟨h3,h4⟩,⟨h5,h6⟩,h8,h9,h7,h1,h2⟩ => ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩,
    fun ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ => ⟨⟨h3,h4⟩,⟨h5,h6⟩,h8,h9,h7,h1,h2⟩⟩

theorem values (p : Parameter) (d : Input p) (x : Plan p) :
    (WholeReference.model p).value d x = (submitted p).value d x := by
  change (gradingModel p).value d x = sub0 p d x
  rw [cover_objective]
  simp only [gold8, P0045.value, personSum, sub0]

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
