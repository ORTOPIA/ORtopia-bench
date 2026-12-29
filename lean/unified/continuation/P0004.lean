import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 160000

def P : Parameter := ⟨1,1,2⟩
def D : Input P := ⟨fun _ => (0: Fin 1),fun _ => 1,fun _ => 1,fun _ => 0,
   fun _ => 1/2,fun _ => 0,fun _ => 0,0,0,10,1/2,1,0,0,0⟩
def X : Decision := ⟨1,1⟩

theorem valid : (model P).accepts D := by
  refine ⟨by decide, by decide, by decide,?_,?_⟩
  · intro h t
    refine ⟨(0:Fin 1),⟨?_,Subsingleton.elim (α := Fin 1) _ _⟩,
      fun i _ => Subsingleton.elim (α := Fin 1) _ _⟩
    have h0 : t = (0:Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [h0]; rfl
  · norm_num [D]

def mySq (v : ℝ) : ℝ := by
  classical
  exact if h : ∃ s : ℝ, 0 ≤ s ∧ s*s = v then Classical.choose h else 0
def tot {n : Nat} (indices : Fin n → Prop) (f : Fin n → ℝ) : ℝ := by
  classical
  exact ∑ r : Fin n, if indices r then f r else 0

theorem totTwo (indices : Fin 2 → Prop) (f : Fin 2 → ℝ) [DecidablePred indices] :
    tot indices f = (if indices 0 then f 0 else 0) + (if indices 1 then f 1 else 0) := by
  unfold tot
  rw [Fin.sum_univ_two]
  by_cases h : indices 0 <;> by_cases g : indices 1 <;> simp [g,h]

theorem usable : (model P).feasible D X := by
  refine ⟨?_,?_,?_,?_,by norm_num [X],by norm_num [X],by norm_num [X]⟩
  · intro j
    have h0 : j = (0:Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    subst j
    let a := fun i : Fin 2 => i.val / 2 = 0 ∧ 0 < i.val
    let b := fun i : Fin 2 => i.val / 2 = 0
    change (1*tot a D.arrivalMean + 0*mySq (tot a fun i => (D.arrivalSD i)^2))/1 +
      (tot b D.serviceMean + 0*mySq (tot b fun i => (D.serviceSD i)^2)) +
      0*mySq ((↑(2:Nat):ℝ)+1)/1 ≤ 10
    have ra : tot a D.arrivalMean = 1 := by rw [totTwo]; norm_num [a,D]
    have rb : tot b D.serviceMean = 1 := by rw [totTwo]; norm_num [b,D]
    rw [ra,rb,zero_mul,zero_mul,zero_mul]
    norm_num
  · intro j i h hi
    have h0 : j.val < 1 := j.isLt
    change i ≤ j.val / 1 at hi
    omega
  · change ((∑ _ : Fin 2,(1:ℝ)/2) + ∑ _ : Fin 1,0*mySq ((↑(2:Nat):ℝ)+1)/1) /
      ((↑(1:Nat):ℝ) * ∑ _ : Fin 2,(1:ℝ)) * 1 ≤ 1 - 1/2
    norm_num
  · change ((∑ _ : Fin 2,(1:ℝ)/2) + ∑ _ : Fin 1,0*mySq ((↑(2:Nat):ℝ)+1)/1) /
      ((↑(1:Nat):ℝ) * ∑ _ : Fin 2,(1:ℝ)) * 1 * 1 ≥
      ((∑ _ : Fin 1, (0:ℝ)) + 0 * mySq (↑(1:Nat):ℝ) * 0) / (↑(1:Nat):ℝ)
    norm_num
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro he
  apply PlanGraph.refOnly (a := model P) (b := submitted P) D X valid usable _ (he P)
  rintro ⟨y,hy,hx,hv⟩
  change y = X at hx
  subst y
  have h := hy.2.2.2.1
  simp only [D,X,P,Batch,WholeReference.Order,zero_mul] at h
  norm_num at h

#print axioms verified
