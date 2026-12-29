import Predicates
import WholeReference
import PlanGraph
import Mathlib.Algebra.BigOperators.Fin

open WholeReference
open scoped BigOperators

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace PlanComparison

private theorem flag_iff (b : Bool) :
    ((if b = true then (1 : ℝ) else 0) = 1) ↔ b = true := by
  cases b <;> simp

private theorem sum_by_entries (n : Nat) (f g : Fin n → ℝ)
    (h : ∀ i, f i = g i) :
    (∑ i, f i) = ∑ i, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (∑ i : Fin n, f i.castSucc) =
        ∑ i : Fin n, g i.castSucc :=
      ih (fun i => f i.castSucc) (fun i => g i.castSucc)
        (fun i => h i.castSucc)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hs, h (Fin.last n)]

-- Binary choices and the candidate upper bound force every noncandidate coordinate to zero.
private theorem edge_domain_iff (p : Parameter) (d : Input p) (x : Plan p) :
    edgeDomain p d x ↔ sub0 p d x ∧ sub1 p d x := by
  constructor
  · intro hd
    refine ⟨fun e => (hd e).1, ?_⟩
    intro e
    change x.buildEdge e ≤ (if d.candidate e = true then (1 : ℝ) else 0)
    cases hc : d.candidate e with
    | false =>
      exact le_of_eq ((hd e).2 hc)
    | true =>
      rcases (hd e).1 with hz | ho
      · exact le_trans (le_of_eq hz) zero_le_one
      · exact le_of_eq ho
  · rintro ⟨hb, hu⟩
    intro e
    refine ⟨hb e, ?_⟩
    intro hc
    have he : x.buildEdge e ≤
        (if d.candidate e = true then (1 : ℝ) else 0) := hu e
    rw [hc] at he
    have hn : (0 : ℝ) ≤ x.buildEdge e := by
      rcases hb e with hz | ho
      · exact le_of_eq hz.symm
      · exact le_trans zero_le_one (le_of_eq ho.symm)
    exact le_antisymm he hn

private theorem edge_spending_iff (p : Parameter) (d : Input p) (x : Plan p)
    (hd : edgeDomain p d x) :
    edgeSpending p d x ↔ sub3 p d x := by
  have hs :
      (∑ e : Fin p.edge,
        if d.candidate e = true then d.edgeCost e * x.buildEdge e else (0 : ℝ)) =
      ∑ e : Fin p.edge, d.edgeCost e * x.buildEdge e := by
    apply sum_by_entries
    intro e
    cases hc : d.candidate e with
    | false =>
      have hz : d.edgeCost e * x.buildEdge e = 0 := by
        rw [(hd e).2 hc, mul_zero]
      exact hz.symm
    | true => rfl
  exact iff_of_eq (congrArg (fun t : ℝ => t ≤ d.edgeBudget) hs)

private theorem second_piece_iff (p : Parameter) (d : Input p) (x : Plan p) :
    secondPiece p d x ↔ sub11 p d x := by
  unfold secondPiece sub11
  simp only [add_sub_assoc]

private theorem edge_link_iff (p : Parameter) (d : Input p) (x : Plan p) :
    edgeLink p d x ↔ sub7 p d x := by
  constructor
  · intro h e hc k
    exact h k e ((flag_iff (d.candidate e)).mp hc)
  · intro h k e hc
    exact h e ((flag_iff (d.candidate e)).mpr hc) k

private theorem node_link_iff (p : Parameter) (d : Input p) (x : Plan p) :
    nodeLink p d x ↔ sub8 p d x := by
  constructor
  · intro h n e j k hg
    have hi : d.incoming n e = true :=
      (flag_iff (d.incoming n e)).mp hg.1
    have hl := h n k e j hi
    rcases hg.2 with hj | hj
    · exact hl.1 ((flag_iff (d.incoming n j)).mp hj)
    · exact hl.2 ((flag_iff (d.outgoing n j)).mp hj)
  · intro h n k e j hi
    have hg := (flag_iff (d.incoming n e)).mpr hi
    constructor
    · intro hj
      exact h n e j k ⟨hg, Or.inl ((flag_iff (d.incoming n j)).mpr hj)⟩
    · intro hj
      exact h n e j k ⟨hg, Or.inr ((flag_iff (d.outgoing n j)).mpr hj)⟩

private theorem feasible_iff (p : Parameter) (d : Input p) (x : Plan p) :
    (WholeReference.model p).feasible d x ↔ actual_constraint p d x := by
  constructor
  · rintro ⟨he, hn, hb, hel, hnl, hfirst, hsecond, hv, hf, hed, hnd⟩
    obtain ⟨hbin, hcap⟩ := (edge_domain_iff p d x).mp hed
    exact ⟨hbin, hcap, hnd,
      (edge_spending_iff p d x hed).mp he,
      hn,
      (fun e k => hf k e),
      (fun r k => hb k r),
      (edge_link_iff p d x).mp hel,
      (node_link_iff p d x).mp hnl,
      hv, hfirst,
      (second_piece_iff p d x).mp hsecond⟩
  · rintro ⟨hbin, hcap, hnd, he, hn, hf, hb, hel, hnl, hv, hfirst, hsecond⟩
    have hed : edgeDomain p d x :=
      (edge_domain_iff p d x).mpr ⟨hbin, hcap⟩
    exact ⟨(edge_spending_iff p d x hed).mpr he,
      hn,
      (fun k r => hb r k),
      (edge_link_iff p d x).mpr hel,
      (node_link_iff p d x).mpr hnl,
      hfirst,
      (second_piece_iff p d x).mpr hsecond,
      hv,
      (fun k e => hf e k),
      hed, hnd⟩

end PlanComparison

-- The identity transfer preserves the entire public plan and its weighted performance sum.
theorem verified : ∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers
    (a := WholeReference.model p) (b := submitted p) rfl ?_ ?_
  · intro d hd x hx
    exact ⟨x, (PlanComparison.feasible_iff p d x).mp hx, rfl, rfl⟩
  · intro d hd x hx
    exact ⟨x, (PlanComparison.feasible_iff p d x).mpr hx, rfl, rfl⟩

#print axioms verified
