import Submission
open WholeReference
noncomputable section
open scoped BigOperators
theorem sameFeasible (p : Parameter) (d : Input p) (x : Decision p) :
    (submitted p).feasible d x ↔ (model p).feasible d x := Iff.rfl
theorem childrenMass {p : Parameter} (d : Input p) (h : H p) (x : Decision p)
    (ok : tree d) (hne : d.depth h < p.extraDepth) :
    (∑ a, (if d.parent a=some h then d.probability a else 0) * difference d x h)
      = d.probability h * difference d x h := by
  rw [← Finset.sum_mul, ((ok.2.2.2 h).2.2.2.1 hne).2]
theorem leaf {p : Parameter} (d : Input p) (ok : tree d) (k : H p)
    (hl : d.depth k = p.extraDepth) (a : H p) : d.parent a ≠ some k := by
  intro ha
  by_cases h0 : a = 0
  · rw [h0,ok.2.1] at ha
    contradiction
  · obtain ⟨b,hb,hd,_⟩ := (ok.2.2.2 a).2.2.1 h0
    have he : b = k := Option.some.inj (hb.symm.trans ha)
    have hle := (ok.2.2.2 a).1
    rw [he,hl] at hd
    omega
theorem sameObjective {p : Parameter} (d : Input p) (x : Decision p) (ok : tree d) :
    (submitted p).value d x = (model p).value d x := by
  let F := difference d x
  let g := fun a : H p => match d.parent a with
    | none => 0
    | some k => F k
  have move : (∑ a, d.probability a * g a) =
      ∑ k, ∑ a, (if d.parent a=some k then d.probability a else 0) * F k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    cases h : d.parent a with
    | none => simp [g,h]
    | some b => simp [g,h,ite_mul]
  change (∑ a, d.probability a * (g a + if d.depth a = p.extraDepth then F a else 0)) =
    ∑ k, d.probability k * F k
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,move,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hl : d.depth k = p.extraDepth
  · simp [hl,leaf d ok k hl]
  · have hlt := lt_of_le_of_ne (ok.2.2.2 k).1 hl
    simp only [if_neg hl,mul_zero,add_zero]
    exact childrenMass d k x ok hlt
theorem compiledEquivalence (p : Parameter) :
    ModelJudge.Equivalent (model p) (submitted p) := by
  refine ModelJudge.equivalentOfTransfers rfl (fun _ => Iff.rfl) ?_ ?_
  · intro d h x hx
    exact ⟨x,hx,rfl,sameObjective d x h.1⟩
  · intro d h x hx
    exact ⟨x,hx,rfl,(sameObjective d x h.1).symm⟩
#print axioms sameObjective
#print axioms compiledEquivalence
end
