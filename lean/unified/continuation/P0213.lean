import Submission
import WholeReference
import PlanGraph

set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace NominationTransfer

open WholeReference
open scoped BigOperators

noncomputable section

variable {p : Parameter}

private def referenceNet (d : Input p) (x : Plan p) (i : Fin p.nodes) : ℝ :=
  (∑ a, if d.tail a = i then x.flow a else 0) -
  (∑ a, if d.head a = i then x.flow a else 0)

section

open Classical
attribute [local instance] Classical.propDecidable

private def candidateNet (d : Input p) (x : Plan p) (i : Fin p.nodes) : ℝ :=
  (∑ a, if d.tail a = i then x.flow a else 0) -
  (∑ a, if d.head a = i then x.flow a else 0)

private def restoreNom (d : Input p)
    (n : {i : Fin p.nodes // d.kind i ≠ Kind.internal} → ℝ)
    (i : Fin p.nodes) : ℝ :=
  if h : d.kind i ≠ Kind.internal then n ⟨i, h⟩ else 0

private theorem restore_internal (d : Input p)
    (n : {i : Fin p.nodes // d.kind i ≠ Kind.internal} → ℝ)
    (i : Fin p.nodes) (hi : d.kind i = Kind.internal) :
    restoreNom d n i = 0 := by
  have hn : ¬ (d.kind i ≠ Kind.internal) := fun h => h hi
  unfold restoreNom
  rw [dif_neg hn]

private theorem restore_external (d : Input p)
    (n : {i : Fin p.nodes // d.kind i ≠ Kind.internal} → ℝ)
    (i : Fin p.nodes) (hi : d.kind i ≠ Kind.internal) :
    restoreNom d n i = n ⟨i, hi⟩ := by
  unfold restoreNom
  rw [dif_pos hi]

end

private theorem same_indicator {q : Prop} {a b : Decidable q} {r : ℝ} :
    @ite ℝ q a r 0 = @ite ℝ q b r 0 := by
  cases Subsingleton.elim a b
  rfl

private theorem net_eq (d : Input p) (x : Plan p) (i : Fin p.nodes) :
    candidateNet d x i = referenceNet d x i := by
  unfold candidateNet referenceNet
  refine congrArg₂ (fun u v : ℝ => u - v) ?_ ?_
  · refine Finset.sum_congr rfl ?_
    intro a _
    exact same_indicator
  · refine Finset.sum_congr rfl ?_
    intro a _
    exact same_indicator

private theorem internal_nomination (d : Input p) (x : Plan p)
    (hx : feasible d x) (i : Fin p.nodes) (hi : d.kind i = Kind.internal) :
    x.nomination i = 0 := by
  have h := hx.2.1 i
  rw [if_pos hi] at h
  exact h

-- Internal nominations are forced to zero, so the two balance cases recover one equality.
private theorem feasibility_iff (d : Input p) (y : (submitted p).Raw d) :
    (submitted p).feasible d y ↔ feasible d ((submitted p).observe d y) := by
  let x : Plan p := (submitted p).observe d y
  have hz : ∀ i, d.kind i = Kind.internal → x.nomination i = 0 :=
    fun i hi => restore_internal d y.2.1 i hi
  change (submitted p).feasible d y ↔ feasible d x
  constructor
  · intro hy
    rcases hy with ⟨hp, hn, hf, he, hi, hpipe, hr⟩
    refine ⟨hp, ?_, ?_, hf, hpipe, hr⟩
    · intro i
      by_cases h : d.kind i = Kind.internal
      · rw [if_pos h]
        exact hz i h
      · rw [if_neg h]
        exact hn i h
    · intro i
      change referenceNet d x i = x.nomination i
      rw [← net_eq d x i]
      by_cases h : d.kind i = Kind.internal
      · have hb : candidateNet d x i = 0 := hi i h
        exact hb.trans (hz i h).symm
      · exact he i h
  · intro hx
    rcases hx with ⟨hp, hn, hb, hf, hpipe, hr⟩
    have hn' : ∀ i, d.kind i ≠ Kind.internal →
        d.nominationLo i ≤ x.nomination i ∧ x.nomination i ≤ d.nominationHi i := by
      intro i h
      have ht := hn i
      rw [if_neg h] at ht
      exact ht
    have he : ∀ i, d.kind i ≠ Kind.internal →
        candidateNet d x i = x.nomination i := by
      intro i _
      exact (net_eq d x i).trans (hb i)
    have hi : ∀ i, d.kind i = Kind.internal → candidateNet d x i = 0 := by
      intro i h
      exact (net_eq d x i).trans ((hb i).trans (hz i h))
    exact ⟨hp, hn', hf, he, hi, hpipe, hr⟩

-- Restricting and restoring nominations preserves the entire plan and all five cost terms.
private theorem lift_plan (d : Input p) (x : Plan p) (hx : feasible d x) :
    PlanGraph.Reachable (submitted p) d x (∑ j, d.component j x) := by
  let n : {i : Fin p.nodes // d.kind i ≠ Kind.internal} → ℝ :=
    fun j => x.nomination j.val
  let y : (submitted p).Raw d := (x.pressure, n, x.flow)
  have hn : restoreNom d n = x.nomination := by
    funext i
    by_cases h : d.kind i = Kind.internal
    · exact (restore_internal d n i h).trans (internal_nomination d x hx i h).symm
    · exact restore_external d n i h
  have he : (submitted p).observe d y = x := by
    exact congrArg (fun f => (⟨x.pressure, f, x.flow⟩ : Plan p)) hn
  refine ⟨y, ?_, he, ?_⟩
  · apply (feasibility_iff d y).mpr
    rw [he]
    exact hx
  · exact congrArg (fun z : Plan p => ∑ j, d.component j z) he

end

end NominationTransfer

theorem verified : ∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d _ x hx
    exact NominationTransfer.lift_plan d x hx
  · intro d _ y hy
    exact ⟨(submitted p).observe d y,
      (NominationTransfer.feasibility_iff d y).mp hy, rfl, rfl⟩

#print axioms verified
