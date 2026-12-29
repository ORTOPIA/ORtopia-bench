import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 250000
def lastStage {p : Parameter} (f : F p) : Stage f := Fin.last (p.intermediate f + 1)
def P : Parameter := ⟨1,2,1,4,fun _ => 0⟩
def moment (j : Fin 2) : Int := if j.val = 0 then 1 else 2
def D : Input P := ⟨fun _ => (0:Fin 2),fun _ => (1:Fin 2),fun _ _ => (0:Fin 1),
   fun _ _ => false,fun _ => moment,fun _ => moment,fun _ _ => 1,fun _ => 1,
   fun _ => 1,fun _ => 2,fun _ => 1,fun _ => 1,fun _ _ => 2,fun _ _ => 2,fun _ _ => 1⟩
def X : Plan P := fun _ j t => decide (moment j ≤ t)

def bit (b : Bool) : Int := if b then 1 else 0
def tick {h : Nat} (t : Fin h) : Int := (t.val : Int) + 1
def diff {p : Parameter} (w : Plan p) (f : F p) (j : Stage f) (t : Int) : Int :=
  bit (w f j t) - bit (w f j (t - 1))
def inWindow {p : Parameter} (d : Input p) (f : F p) (j : Stage f) (t : Int) : Prop :=
  d.low f j ≤ t ∧ t ≤ d.high f j

def rows {p : Parameter} (d : Input p) (w : Plan p) : Prop :=
    (∀ f j t, (t < d.low f j → w f j t = false) ∧ (d.high f j ≤ t → w f j t = true)) ∧
    (∀ k t, (∑ f, if d.origin f = k then diff w f 0 (tick t) else 0) ≤ d.departCap k t) ∧
    (∀ k t, (∑ f, if d.destination f = k then diff w f (lastStage f) (tick t) else 0) ≤ d.arriveCap k t) ∧
    (∀ j t, (∑ f, ∑ i : Fin (p.intermediate f), if d.sector f i = j then
      bit (w f i.succ.castSucc (tick t)) - bit (w f i.succ.succ (tick t)) else 0) ≤ d.sectorCap j t) ∧
    (∀ f (i : Leg f) t, inWindow d f i.castSucc t →
      bit (w f i.succ (t + d.transit f i)) ≤ bit (w f i.castSucc t)) ∧
    (∀ f g t, d.connection f g = true → inWindow d g 0 t →
      bit (w g 0 t) ≤ bit (w f (lastStage f) (t - d.turnaround f))) ∧
    (∀ f j t, inWindow d f j t → bit (w f j (t - 1)) ≤ bit (w f j t))

theorem db (a b : Bool) : bit a - bit b ≤ (↑(2:Nat):Int) := by
  cases a <;> cases b <;> norm_num [bit]
theorem bt (a : Bool) : bit a ≤ 1 := by cases a <;> norm_num [bit]

theorem valid : (model P).accepts D := by
  refine ⟨?_,fun _ _ => Nat.zero_lt_succ 0,?_⟩
  · intro f j
    change 1 ≤ moment j ∧ moment j ≤ moment j ∧ moment j ≤ (4:Int)
    unfold moment; split <;> norm_num
  · simp [D]

theorem usable : (model P).feasible D X := by
  change rows D X
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro f j t
    change (t < moment j → decide (moment j ≤ t) = false) ∧
      (moment j ≤ t → decide (moment j ≤ t) = true)
    simp
  · intro k t
    change (∑ f : Fin 1, if D.origin f = k then diff X f 0 (tick t) else 0) ≤ (↑(2:Nat):Int)
    rw [Fin.sum_univ_one]
    split
    · exact db _ _
    · norm_num
  · intro k t
    change (∑ f : Fin 1, if D.destination f = k then diff X f (lastStage (p:=P) f) (tick t) else 0) ≤ (↑(2:Nat):Int)
    rw [Fin.sum_univ_one]
    split
    · exact db _ _
    · norm_num
  · intro j t
    have hz (f : F P) (f0 : Fin (P.intermediate f) → Int) : (∑ i, f0 i) = 0 := by
      change (∑ i : Fin 0, f0 i) = 0
      simp
    simp only [hz,Finset.sum_const_zero]
    exact Int.ofNat_nonneg _
  · intro f i t h
    have h' : moment i.castSucc ≤ t := h.1
    rw [show X f i.castSucc t = true from decide_eq_true h']
    exact bt _
  · simp [D]
  · intro f j t h
    have h' : moment j ≤ t := h.1
    rw [show X f j t = true from decide_eq_true h']
    exact bt _

theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro he
  apply PlanGraph.refOnly (a := model P) (b := submitted P) D X valid usable _ (he P)
  rintro ⟨y,hy,hx,hv⟩
  change y.1 = X at hx
  have hh := hy.1 0 2 (Or.inr ⟨by decide,by norm_num [P]⟩) (0:Fin 1) (1:Fin 2) 2
    (Or.inr (Or.inr (by norm_num)))
  rw [hx] at hh
  norm_num [X,moment] at hh

#print axioms verified
