import Submission
import PlanGraph
import Mathlib.Tactic.Linarith
set_option linter.unusedVariables false
set_option maxRecDepth 3600

namespace QueueProof
open WholeReference
open scoped BigOperators
noncomputable section
variable {n : ℕ} (a t : Fin n → ℝ)

def state (k : ℕ) : ℝ := Nat.rec (motive := fun _ => ℝ) 0
  (fun j prev => ∑ i, if i.val = j then max (a i) (prev + t i) else 0) k

def start (i : Fin n) : ℝ := ∑ k : Fin n, if k.val + 1 = i.val then a k else 0

def segment (i j : Fin n) : ℝ :=
  start a i + ∑ k, if i ≤ k ∧ k ≤ j then t k else 0

theorem self (j : Fin n) : segment a t j j = start a j + t j := by
  unfold segment
  simp [le_antisymm_iff.symm,eq_comm]

theorem step (i j k : Fin n) (h : k.val = j.val+1) :
    segment a t i k = segment a t i j + (if i ≤ k then t k else 0) := by
  have s : (∑ m : Fin n, if i ≤ m ∧ m ≤ k then t m else 0) =
      ∑ m : Fin n, ((if i ≤ m ∧ m ≤ j then t m else 0) +
        (if m = k then (if i ≤ k then t k else 0) else 0)) := by
    apply Finset.sum_congr rfl
    intro m _
    by_cases e : m = k
    · subst m
      simp [show ¬ k ≤ j by omega]
    · have hle : m ≤ k ↔ m ≤ j := by omega
      simp only [if_neg e,add_zero,hle]
  unfold segment
  rw [s,Finset.sum_add_distrib]
  simp [add_assoc]

theorem optimal (ht : ∀ i, 0 ≤ t i) (j : Fin n) :
    0 ≤ state a t j.val + t j ∧
    (∀ i, i ≤ j → segment a t i j ≤ state a t j.val + t j) ∧
    (∃ i, i ≤ j ∧ segment a t i j = state a t j.val + t j) := by
  generalize hv : j.val = l
  induction l generalizing j with
  | zero =>
    have zs : start a j = 0 := by simp [start,hv]
    have ze : segment a t j j = state a t 0 + t j := by rw [self,zs]; rfl
    refine ⟨by simpa [state] using ht j,?_,⟨j,le_rfl,ze⟩⟩
    intro i hi
    have : i = j := by omega
    subst i
    exact le_of_eq ze
  | succ k ih =>
    let b : Fin n := ⟨k,by omega⟩
    have eb : b.val = k := rfl
    obtain ⟨hn,hu,i,hi,he⟩ := ih b eb
    have ep (l : Fin n) : l.val = k ↔ l = b := ⟨fun he => Fin.ext he,fun he => by rw [he]⟩
    have en : state a t (k+1) = max (a b) (state a t k + t b) := by
      change (∑ l : Fin n, if l.val = b.val then max (a l) (state a t k + t l) else 0) = _
      simp [ep]
    have es : start a j = a b := by
      unfold start
      rw [hv,← eb]
      simp [ep]
    have ss := step a t i b j hv
    have ij : i ≤ j := by omega
    rw [if_pos ij,he] at ss
    rw [en]
    refine ⟨add_nonneg (hn.trans (le_max_right _ _)) (ht j),?_,?_⟩
    · intro l hl
      by_cases e : l = j
      · subst l
        rw [self,es]
        exact add_le_add_right (le_max_left _ _) _
      · rw [step a t l b j hv,if_pos hl]
        exact add_le_add_right ((hu l (by omega)).trans (le_max_right _ _)) _
    · rcases le_total (a b) (state a t k+t b) with h|h
      · rw [max_eq_right h]
        exact ⟨i,ij,ss⟩
      · rw [max_eq_left h]
        exact ⟨j,le_rfl,by rw [self,es]⟩

theorem maximum (ht : ∀ i, 0 ≤ t i) (j : Fin n) :
    sSup (Set.range (fun i => if i ≤ j then segment a t i j else 0)) =
      state a t j.val + t j := by
  apply IsGreatest.csSup_eq
  obtain ⟨hn,hu,i,hi,he⟩ := optimal a t ht j
  refine ⟨⟨i,by dsimp only; rw [if_pos hi,he]⟩,?_⟩
  rintro _ ⟨l,rfl⟩
  dsimp only
  split
  · exact hu l (by assumption)
  · exact hn

theorem cost {p : Parameter} (d : Input p) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  apply congrArg (fun z : ℝ => z / (p.nSample : ℝ))
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro j _
  have h := maximum (fun i => (x.nextAppointment i : ℝ))
    (fun i => (d.duration s i : ℝ)) (fun i => Nat.cast_nonneg _) j
  unfold segment start at h
  rw [h]
  simp only [neg_sub, max_comm (0:ℝ)]
  rfl

theorem ok {p : Parameter} (d : Input p) (x : Plan p) : (submitted p).feasible d x := by
  intro s
  dsimp only
  rw [Nat.cast_zero,add_zero]

end
end QueueProof
open QueueProof
theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine ⟨rfl,?_⟩
  intro d _ plan v
  constructor
  · rintro ⟨x,_,hp,hv⟩
    exact ⟨x,ok d x,hp,(cost d x).symm.trans hv⟩
  · rintro ⟨x,_,hp,hv⟩
    exact ⟨x,True.intro,hp,(cost d x).trans hv⟩
#print axioms verified
