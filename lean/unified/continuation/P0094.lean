import Submission
import PlanGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
elab "expandHidden " n:ident : tactic => do
  let nm := Lean.Name.num `_private.WholeReference 0 ++ n.getId
  Lean.Elab.Tactic.deltaTarget #[nm]

variable {p : Parameter}
elab "origChain" : term => pure (Lean.mkConst (Lean.Name.num `_private.WholeReference 0 ++ `WholeReference.chain))
elab "origDist" : term => pure (Lean.mkConst (Lean.Name.num `_private.WholeReference 0 ++ `WholeReference.tripDistance))

private abbrev Ch : ∀ {p : Parameter}, Input p → ℝ → N p → ℝ → List (I p × ℝ) → Prop := fun {_} d => origChain d
private abbrev Dist : ∀ {p : Parameter}, Input p → N p → List (I p × ℝ) → ℝ := fun {_} d => origDist d
private def steps (d : Input p) (r : ℝ) (u : N p) (s : ℝ) (l : List (I p × ℝ)) :=
  ∀ i : Fin l.length, d.earliest (l.get i).1 ≤ (l.get i).2 ∧ (l.get i).2 ≤ d.latest (l.get i).1 ∧
    (i.val=0 → s + (u.elim 0 d.service + d.driveTime u (some (l.get i).1)) ≤ (l.get i).2) ∧
    (∀ j : Fin l.length, j.val = i.val.succ →
      (l.get i).2 + (d.service (l.get i).1 + d.driveTime (some (l.get i).1) (some (l.get j).1)) ≤ (l.get j).2) ∧
    (i.val.succ = l.length → r = (l.get i).2 + (d.service (l.get i).1 + d.driveTime (some (l.get i).1) none))

private lemma ch_eq (d : Input p) (r : ℝ) (u : N p) (s : ℝ) (l : List (I p × ℝ)) (hl : l ≠ []) :
    Ch d r u s l ↔ steps d r u s l := by
  induction l generalizing u s with
  | nil => contradiction
  | cons a l ih =>
    rcases a with ⟨i,t⟩
    change (s + (u.elim 0 d.service + d.driveTime u (some i)) ≤ t ∧ d.earliest i ≤ t ∧ t ≤ d.latest i ∧ Ch d r (some i) t l) ↔ _
    cases l with
    | nil =>
      change (s + (u.elim 0 d.service + d.driveTime u (some i)) ≤ t ∧
         d.earliest i ≤ t ∧ t ≤ d.latest i ∧ r = t + (d.service i + d.driveTime (some i) none)) ↔ _
      simp [steps,Fin.forall_fin_succ]
      tauto
    | cons a l =>
      rw [ih _ _ (by simp)]
      simp [steps,Fin.forall_fin_succ]
      tauto

private def indexed (d : Input p) (u : N p) (l : List (I p × ℝ)) :=
  (∑ i : Fin l.length, if i.val=0 then d.distance u (some (l.get i).1) else 0) +
  (∑ i : Fin l.length, ∑ j : Fin l.length, if j.val=i.val.succ then d.distance (some (l.get i).1) (some (l.get j).1) else 0) +
  (∑ i : Fin l.length, if i.val.succ = l.length then d.distance (some (l.get i).1) none else 0)

private lemma dist_eq (d : Input p) (u : N p) (l : List (I p × ℝ)) (hl : l ≠ []) :
    Dist d u l = indexed d u l := by
  induction l generalizing u with
  | nil => contradiction
  | cons a l ih =>
    rcases a with ⟨i,t⟩
    change d.distance u (some i) + Dist d (some i) l = _
    cases l with
    | nil =>
      change d.distance u (some i) + d.distance (some i) none = _
      simp [indexed,Fin.sum_univ_succ]
    | cons a l =>
      rw [ih _ (by simp)]
      simp [indexed,Fin.sum_univ_succ,add_assoc]

private def cnt (x : Plan p) (P : Trip p → Prop) : Nat := by
  classical
  exact (x.filter P).card

private lemma filterEq (x : Plan p) (P : Trip p → Prop) [DecidablePred P] :
    (x.filter P).card = cnt x P := by
  unfold cnt
  congr 2

private lemma feasEq (d : Input p) (hd : (model p).accepts d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [model,submitted]
  expandHidden WholeReference.tripFeasible
  expandHidden WholeReference.countTrips
  expandHidden WholeReference.startSlot
  expandHidden WholeReference.finish
  simp only [Finset.sum_boole,filterEq,Nat.cast_id,Nat.cast_succ,ge_iff_le]
  constructor
  · rintro ⟨T,C,F,W⟩
    refine ⟨?_,?_,?_,C,fun t ht => F t ht.1 (le_of_lt ht.2),W⟩
    · intro r hr
      obtain ⟨hn,nd,_,ha,_,hg,_⟩ := T r hr
      have h := nd.length_le_card
      simp [I] at h
      exact ⟨List.length_pos.mpr hn,h,nd,ha,hg⟩
    · intro r hr
      obtain ⟨_,_,ha,_,_,_,hb,hc,he⟩ := T r hr
      exact ⟨ha,hb,hc,he⟩
    · intro r hr
      have hh := (ch_eq d r.returned none r.depart r.visits (T r hr).1).mp (T r hr).2.2.2.2.1
      simpa only [steps,Option.elim_none,zero_add] using hh
  · rintro ⟨A,B,D,C,F,W⟩
    refine ⟨?_,C,?_,W⟩
    · intro r hr
      obtain ⟨hl,_,hn,hdp,hu⟩ := A r hr
      obtain ⟨ha,hb,hc,he⟩ := B r hr
      have hn0 : r.visits ≠ [] := List.length_pos.mp hl
      refine ⟨hn0,hn,ha,hdp,(ch_eq _ _ _ _ _ hn0).mpr ?_,hu,hb,hc,he⟩
      simpa only [steps,Option.elim_none,zero_add] using D r hr
    · intro t ht hle
      rcases lt_or_eq_of_le hle with hlt|heq
      · exact F t ⟨ht,hlt⟩
      subst t
      have hf := hd.2.2.2.2.2
      have hf' (u : U p) : (if u.val + 1 = p.slots then d.horizon else ((u.val : ℝ)+1)*d.slotLength) ≤ d.horizon :=
        (hf u).2
      unfold cnt
      have hn (r : Trip p) := not_lt_of_ge (hf' r.lastSlot)
      simp [hn]

private lemma valEq (d : Input p) (x : Plan p) (hx : (model p).feasible d x) :
    (model p).value d x = (submitted p).value d x := by
  simp only [model,submitted]
  apply Finset.sum_congr rfl
  intro r hr
  exact dist_eq d none r.visits (hx.1 r hr).1

theorem verified : ∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers (a := model p) (b := submitted p) rfl
  · intro d hd x hx
    exact ⟨x,(feasEq d hd x).mp hx,rfl,(valEq d x hx).symm⟩
  · intro d hd x hx
    have hr := (feasEq d hd x).mpr hx
    exact ⟨x,hr,rfl,valEq d x hr⟩
#print axioms verified
end
