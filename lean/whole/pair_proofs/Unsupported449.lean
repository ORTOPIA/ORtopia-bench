import PlanGraph
import Submission
namespace Unsupported449
open FleetContinuationScopes PlanGraph
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
attribute [local instance] Classical.propDecidable
open private moves score best consistency coefficient baseData immediate from SelectedModel

-- All data are stationary, hence any shift of period indices is irrelevant.
abbrev P : Parameter := ⟨1,1,1,1⟩
def S : State P := fun _ => 1
def Z : Demand P := fun _ _ _ => 0
def H : Demand P := fun _ _ _ => 1
def mass (v : Demand P) : ℝ := if v = Z then 1 else 0
def D : Input P := ⟨S,fun _ => true,fun _ _ _ _ => 0,fun _ _ _ => 0,fun _ _ => mass⟩
abbrev Send := I P → I P → Mode P → ℕ
def empty : Send := fun _ _ m => if m = none then 1 else 0
def load : Send := fun _ _ m => if m = none then 0 else 1
def X : Decision P := ⟨empty,S,fun _ _ => true⟩
def A : Rule P := ⟨fun _ _ _ => X⟩

theorem supported (v : Demand P) (h : 0 < mass v) : v = Z := by
  by_contra ne
  simp [mass,ne] at h

theorem onlyEmpty (x : Decision P) (h : moves D S Z x) : x.send = empty := by
  funext i j m
  have noneLoaded (i j : I P) (l : L P) : x.send i j (some l) = 0 :=
    Nat.eq_zero_of_le_zero (h.2.2 i j l)
  cases m with
  | some l => simpa [empty] using noneLoaded i j l
  | none =>
    have eq := h.1 i
    have j0 : j = (0 : Fin 1) := Subsingleton.elim _ _
    rw [j0]
    simpa [I,P,Mode,Fintype.sum_option,noneLoaded,empty,S] using eq

theorem accepted : (WholeReference.model P).accepts (.inr D) := by
  have hs : Summable mass := by
    apply summable_of_ne_finset_zero (s := {Z})
    intro v hv
    simp only [Finset.mem_singleton] at hv
    exact if_neg hv
  have hm : (∑' v, mass v) = 1 := by simp [mass]
  refine ⟨⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _,?_,?_,?_⟩,fun _ => rfl⟩
  · simp [D,S,I,P]
  · intro _ _ _ _ _ _
    exact le_refl (0 : ℝ)
  · intro _ _ s sum
    have eq : s = S := by
      funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      rw [hi]
      simpa [S,I,P] using sum
    subst s
    refine ⟨?_,hs,hm,?_⟩
    · intro v
      change 0 ≤ mass v
      unfold mass
      split <;> simp
    · intro v h x y a b
      have z := supported v h
      subst v
      exact (onlyEmpty x a.1).trans (onlyEmpty y b.1).symm

theorem feasible : (WholeReference.model P).feasible (.inr D) A := by
  change ∀ v : Demand P, 0 < mass v → best .supplied D 0 S v X ∧ True
  intro v h
  rw [supported v h]
  refine ⟨⟨?_,?_⟩,trivial⟩
  · simp [moves,X,empty,D,S,Z,I,L,Q,P,Mode,Fintype.sum_option]
  · intro y _
    simp [score,coefficient,immediate,D]

def allowed (q : Send) :=
  (∀ i, (∑ j, ∑ m, q i j m) = S i) ∧ ∀ i j l, q i j (some l) ≤ H i j l

theorem rejected : ¬ ∃ y, (submitted P).feasible (.inr D) y := by
  rintro ⟨⟨a,u⟩,h⟩
  cases a with
  | inl _ => exact h.1
  | inr r =>
    have legal := h.2.2.2.2.2.1
    have sum : (∑ i, S i) = P.fleet := by simp [S,I,P]
    have fixed := legal (0 : Fin 1) S sum H
    have uniq : ∀ q : Send, allowed q → q = r 1 S H := by
      intro q hq
      by_contra ne
      have less := (fixed.2 q ⟨hq,ne⟩).2
      simp [D] at less
    have e := uniq empty (by simp [allowed,S,H,empty,Mode,Fintype.sum_option,I,P])
    have l := uniq load (by simp [allowed,S,H,load,Mode,Fintype.sum_option,I,P,L])
    have bad : (1 : ℕ) = 0 := congrArg (fun q : Send => q (0 : Fin 1) (0 : Fin 1) none)
      (e.trans l.symm)
    exact Nat.one_ne_zero bad

theorem separation : ¬ ∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro all
  refine refOnly (a := WholeReference.model P) (b := submitted P)
    (.inr D) A accepted feasible ?_ (all P)
  rintro ⟨y,hy,_,_⟩
  exact rejected ⟨y,hy⟩

end
end Unsupported449
#print axioms Unsupported449.accepted
#print axioms Unsupported449.feasible
#print axioms Unsupported449.rejected
#print axioms Unsupported449.separation
