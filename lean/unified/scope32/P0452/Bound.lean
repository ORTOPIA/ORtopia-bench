import CheckSubmission
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
noncomputable section
namespace Full452
open CompleteCareAction Care
open scoped BigOperators
open Classical
attribute [local instance] Classical.propDecidable
variable {p : GParam} {d : Input p}

def Guard (d : Input p) (f : Pair p → ℝ) := ∃ M, ∀ z, member d z → |f z| ≤ M
variable {f g : Pair p → ℝ}
theorem Guard.add (hf : Guard d f) (hg : Guard d g) :
    Guard d (fun z => f z + g z) := by
  obtain ⟨M,h⟩ := hf
  obtain ⟨N,j⟩ := hg
  exact ⟨M+N,fun z hz => (abs_add_le _ _).trans (add_le_add (h z hz) (j z hz))⟩
theorem Guard.scale (hf : Guard d f) (a : ℝ) :
    Guard d (fun z => f z * a) := by
  obtain ⟨M,h⟩ := hf
  exact ⟨M*|a|,fun z hz => (abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (h z hz) (abs_nonneg a))⟩
theorem Guard.lscale (hf : Guard d f) (a : ℝ) :
    Guard d (fun z => a * f z) := by
  simpa only [mul_comm a] using hf.scale a
theorem Guard.sum {ι : Type} [Fintype ι] {y : ι → Pair p → ℝ}
    (h : ∀ i, Guard d (y i)) : Guard d (fun z => ∑ i, y i z) := by
  let m := fun i => Classical.choose (h i)
  exact ⟨∑ i, m i,fun z hz => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ => Classical.choose_spec (h i) z hz))⟩

theorem boundedCost (hd : (gold p).accepts d) : Guard d (fun z => immediate d z.2) := by
  have rej (k : K p) (l : L p) : Guard d (fun z => (z.2.reject k l:ℝ)) := by
    refine ⟨(d.ybound k l:ℝ),?_⟩
    intro z hz
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    apply Nat.cast_le.mpr
    exact (Nat.le_add_right _ _).trans ((hz.2.1 k l).1.le.trans (hz.1.2 k l))
  have divt (k : K p) (l : L p) : Guard d (fun z => (z.2.divert k l:ℝ)) := by
    refine ⟨((∑ j, d.xbound 0 k l j) + d.ybound k l : ℕ),?_⟩
    intro z hz
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    apply Nat.cast_le.mpr
    exact (hz.2.1 k l).2.2.trans (Nat.add_le_add
      (Finset.sum_le_sum (fun j _ => (hz.1.1 0 k l j).1)) (boundedAssign hz 0 k l))
  have ot : Guard d (fun z => z.2.overtime) := by
    refine ⟨d.maxOvertime,?_⟩
    intro z hz
    obtain ⟨_,_,_,_,_,hn,hm,_⟩ := hz.2
    rwa [abs_of_nonneg hn]
  have tr : Guard d (fun z => z.2.travel) := by
    refine ⟨d.maxShift+d.maxOvertime,?_⟩
    intro z hz
    obtain ⟨_,_,_,ht,_,_,hm,he,hh⟩ := hz.2
    rw [abs_of_nonneg ht]
    refine le_trans ?_ (hh.trans (add_le_add_left hm _))
    rw [he]
    apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg _ (hd.2.2.2.2.2.2.2.2 k).2.2.2.2.1
    exact Finset.sum_nonneg (fun l _ => sub_nonneg.mpr
      (Nat.cast_le.mpr (hz.2.1 k l).2.2))
  exact Guard.add (Guard.add (Guard.sum fun k => Guard.sum fun l =>
    Guard.add ((((rej k l).scale d.rejectWeight).scale (d.service k)).scale
      (∑ j : J p k, ((j.val+1:Nat):ℝ)*d.visitMass k j))
      (((divt k l).scale d.divertWeight).scale (d.service k))) (tr.lscale d.travelWeight))
    (ot.lscale d.overtimeWeight)

theorem boundedColumn (i : Idx p) : Guard d (fun z => col d z i) := by
  obtain ⟨M,h⟩ := ((finiteCols d).1.image (fun u => |u i|)).bddAbove
  exact ⟨M,fun z hz => h ⟨_, (finiteCols d).2 z hz,rfl⟩⟩

theorem Guard.weighted (hf : Guard d f) {w : Weights p} (hw : Summable w)
    (h : ∀ z, 0 ≤ w z ∧ (w z ≠ 0 → member d z)) :
    Summable (fun z => w z * f z) := by
  obtain ⟨M,hM⟩ := hf
  apply Summable.of_norm_bounded _ (hw.mul_right M)
  intro z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h z).1]
  by_cases hz : w z = 0
  · simp only [hz,zero_mul,le_refl]
  · exact mul_le_mul_of_nonneg_left (hM z ((h z).2 hz)) (h z).1
end Full452
end
#print axioms Full452.boundedCost
#print axioms Full452.boundedColumn
#print axioms Full452.Guard.weighted
