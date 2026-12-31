import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/- P0460. One-day cycle. The same unit arrives for terminal 2 at terminal
   0 each morning. The catalog allows holding or forwarding to terminal 1
   only. Both actions trigger outsourcing, at different receiving terminals.
   All directed distances from 0 cost two and from 1,2 cost one,
   except the zero diagonal. Discount 1/2. No simulated horizon. -/
namespace Freight
open PhysicalFreight ModelJudge
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

abbrev p : Parameter := ⟨3,0,1,1⟩
abbrev N := I p
def fee (i j : N) : ℝ := if i=j then 0 else if i=0 then 2 else 1
def empty : Move p := fun _ _ _ _ => 0
def send : Move p := fun i j k _ => if i=0 ∧ j=1 ∧ k=2 then 1 else 0
def unit : Cargo p := fun i k _ => if i=0 ∧ k=2 then 1 else 0

def d : Input p where
  day := fun _ => 0
  stock := fun _ => unit
  start := 0
  capacity := fun _ i j => if i=j then 0 else 1
  distance := fee
  alt := fun i k => (⟨(3-i.val-k.val)%3, Nat.mod_lt _ (by decide)⟩,k)
  catalog := fun _ => {empty,send}
  release := fun _ _ => 0
  manifest := fun _ _ => unit
  mass := fun _ _ => 1
  shortest := fee
  minDays := fun _ i j => if i=j then 0 else 1
  threshold := 1
  unitRevenue := 3
  lateCost := 1
  outCost := 1
  discount := 1/2

theorem nonneg (i j : N) : 0 ≤ fee i j := by
  unfold fee
  split_ifs <;> norm_num

theorem triangle (i z j : N) : fee i j ≤ fee i z + fee z j := by
  by_cases h : i=z
  · subst z
    simp [fee]
  by_cases hij : i=j
  · subst j
    simpa [show fee i i = 0 by simp [fee]] using add_nonneg (nonneg i z) (nonneg z i)
  have h₁ : fee i j = fee i z := by simp [fee,hij,h]
  rw [h₁]
  exact le_add_of_nonneg_right (nonneg _ _)

theorem shortest (zs : List N) (i j : N) (c : ℝ)
    (h : flatPath d zs i j c) : fee i j ≤ c := by
  induction zs generalizing i c with
  | nil =>
    rw [flatPath] at h
    simp [fee,h.1,h.2]
  | cons z rest ih =>
    rw [flatPath] at h
    have hl := ih z _ h.2
    change fee z j ≤ c - fee i z at hl
    linarith [triangle i z j]

theorem metric : metricOK d := by
  constructor
  · intro t i j
    change paths d (if i=j then 0 else 1) t i j ∧ _
    by_cases h : i=j
    · subst j
      simp [d,paths]
    rw [if_neg h]
    constructor
    · rw [paths]
      exact ⟨j, Or.inr (by simp [d,h]), by simp [paths]⟩
    · intro n hn
      cases n with
      | zero => exact (h (by simpa [paths] using hn)).elim
      | succ n => simp [d,h]
  · intro i j
    refine ⟨?_,fun zs c hc => shortest zs i j c hc⟩
    by_cases h : i=j
    · exact ⟨[], by simp [flatPath,d,fee,h]⟩
    refine ⟨[j], ?_⟩
    rw [flatPath]
    exact ⟨⟨0,by simp [d,h]⟩,by simp [flatPath,d]⟩

theorem out (t : Day p) (j k : N) (l : Day p) (h : j ≠ k) :
    outsourced d t j k l := by
  simp [outsourced,age,d,p,h]

theorem cleared (s : S p) (a : Move p) (j k : N) (l : Day p) :
    carry d s a j k l = 0 := by
  unfold carry
  exact if_pos (or_iff_not_imp_left.mpr (out _ _ _ _))

theorem renew (s : S p) (a : Move p) (o : O p) (z : S p) : successor d s a o z := by
  refine ⟨by rfl,?_⟩
  intro i k l
  rw [cleared]
  exact (Nat.zero_add _).symm

theorem initialAll (s : S p) : initial d s := ⟨rfl, 0, rfl⟩

theorem accept : (WholeReference.model p).accepts d := by
  refine ⟨by norm_num [d],by norm_num [d], metric, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨initialAll _,fun _ _ _ => Subsingleton.elim ..,fun _ => ⟨0,rfl,rfl⟩,?_,
       fun s => ⟨s, initialAll s, Relation.ReflTransGen.refl⟩⟩
    intro s a _
    exact ⟨fun o => ⟨0,renew s a o _⟩,fun i k l h => (by simp [cleared] at h)⟩
  · intro t
    refine ⟨by norm_num [d,p],fun o => by norm_num [d],?_⟩
    change empty ∈ ({empty,send} : Finset (Move p))
    simp
  · intro t i
    simp [d]
  · decide
  · decide

theorem listed (s : S p) : actionOK d s send := by
  refine ⟨?_,?_,?_,?_⟩
  · change send ∈ ({empty,send} : Finset (Move p))
    simp
  · decide
  · change ∀ i j : N, (∑ k, ∑ l, send i j k l) ≤ (if i=j then 0 else 1)
    decide
  · change ∀ i k l, (∑ j, send i j k l) ≤ unit i k l
    decide

theorem menu (a : Move p) : a ∈ d.catalog 0 ↔ a=empty ∨ a=send := by
  change a ∈ ({empty,send} : Finset (Move p)) ↔ _
  simp

theorem costs (s : S p) : reward d s send = -1 ∧ reward d s empty = -2 := by
  have hs : ∀ (z : S p) (i j k : N) (l : Day p), flow d z send i j k l =
      if i=0 ∧ j=1 ∧ k=2 then 1 else 0 := by decide
  have hw : ∀ (z : S p) (i j k : N) (l : Day p), flow d z empty i j k l =
      if i=0 ∧ j=0 ∧ k=2 then 1 else 0 := by decide
  have h02 : (0:N) ≠ 2 := by decide
  have h12 : (1:N) ≠ 2 := by decide
  simp only [reward,hs,hw]
  norm_num [outsourced,age,fee,d,p,Fin.sum_univ_succ,h02,h12,h02.symm,h12.symm]

def policy : Policy p := ⟨fun _ => send, fun _ => -2⟩

theorem feasible : (WholeReference.model p).feasible d policy := by
  intro s
  refine ⟨listed s,?_⟩
  simp only [policy, (costs s).1,renew,if_true]
  norm_num [d,p]

theorem reference : Attains (WholeReference.model p) d (fun _ => send) (-2) :=
  ⟨accept,policy,feasible,rfl,rfl⟩

theorem impossible (v : ℝ) :
    ¬ PlanGraph.Reachable (submitted p) d (fun _ => send) v := by
  rintro ⟨x,hx,obs,_⟩
  change x.1 = fun _ => send at obs
  have positive : 0 < x.1 0 0 1 2 0 := by rw [obs]; decide
  have cap := hx.2.2.2.1 0 0 rfl 0 1 2 0 positive
  rcases cap.2 with h|h
  · exact (by decide : (1:N) ≠ 2) h
  · exact (Nat.not_lt_zero _) h.1

theorem different : ¬ ∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q) := by
  intro h
  exact impossible (-2) (((h p).2 d accept _ _).mp reference.2)
end
end Freight
#print axioms Freight.reference
#print axioms Freight.impossible
#print axioms Freight.different
