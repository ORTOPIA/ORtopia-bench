import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

open WholeReference
open scoped BigOperators

noncomputable section

namespace P0492

-- One customer has unit storage, two possible demands, zero discount,
-- and a unit holding charge. The idle policy is optimal in both states.
abbrev sampleSize : Parameter :=
  ⟨1, 1, 2, 1, fun _ => 1⟩

def zeroRoute : Itinerary sampleSize where
  visits := fun _ _ => 0
  quantity := fun _ _ => 0

def sampleInput : Input sampleSize where
  storage := fun _ => 1
  tripTime := fun _ => 1
  vehicleCapacity := 1
  work := 1
  day := 2
  demand := fun o _ => 1 + (o.val : ℝ)
  prob := fun _ => 1 / 2
  discount := 0
  deliveryReward := fun _ => ⟨0, [], 0⟩
  holding := fun _ => ⟨0, [], 1⟩
  shortage := fun _ => ⟨0, [], 0⟩
  visitCost := fun _ => 1
  initial := fun _ => false
  policy := fun _ => zeroRoute
  simLength := fun _ => 1
  priorWeight := fun _ _ => 1
  prior := fun _ _ _ => 1 / 2

def sampleIteration : Iteration sampleSize where
  customer := fun c b _ => -stock sampleInput c b
  continuation := fun s => -stock sampleInput 0 (s 0)
  improved := fun _ => zeroRoute

def samplePlan : Plan sampleSize := fun _ => sampleIteration

theorem stockBound (c : C sampleSize) (b : Bool) :
    stock sampleInput c b ≤ sampleInput.storage c := by
  cases b <;> norm_num [stock, sampleInput]

theorem zeroAllowed (s : State sampleSize) :
    allowed sampleInput s zeroRoute := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    norm_num [zeroRoute, sampleInput]
  · intro c v
    simp [zeroRoute]
  · intro c
    simpa [total, zeroRoute] using stockBound c (s c)

theorem knotless (t : ℝ) :
    ordered (⟨0, [], t⟩ : Tariff) := by
  change List.Pairwise (· < ·) [(0 : ℝ)]
  exact List.Pairwise.cons (by simp) List.Pairwise.nil

theorem accepted : (model sampleSize).accepts sampleInput := by
  refine ⟨by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, zeroAllowed⟩
  · norm_num [sampleInput]
  · norm_num [sampleInput]
  · norm_num [sampleInput]
  · norm_num [sampleInput]
  · norm_num [sampleInput]
  · intro o
    norm_num [sampleInput]
  · change (∑ _ : Fin 2, (1 / 2 : ℝ)) = 1
    norm_num [Fin.sum_univ_two]
  · intro i j h
    have he := congrFun h (0 : Fin 1)
    change 1 + (i.val : ℝ) = 1 + (j.val : ℝ) at he
    have hv : (i.val : ℝ) = (j.val : ℝ) := add_left_cancel he
    apply Fin.ext
    exact_mod_cast hv
  · intro c
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
      knotless 0, knotless 1, knotless 0, ?_⟩
    · norm_num [sampleInput]
    · norm_num [sampleInput]
    · norm_num [sampleInput]
    · norm_num [sampleInput, sampleSize]
    · norm_num [sampleInput, sampleSize]
    · intro o
      change (1 : ℝ) ≤ 1 + (o.val : ℝ)
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · intro b
      refine ⟨?_, ?_, ?_⟩
      · norm_num [sampleInput]
      · intro k
        norm_num [sampleInput]
      · change (∑ _ : Fin 2, (1 / 2 : ℝ)) = 1
        norm_num [Fin.sum_univ_two]
  · intro u
    change 0 < (1 : Nat)
    decide

theorem payoff (joint : Bool) (c : C sampleSize) (b : Bool)
    (n : Nat) (q : ℝ) :
    immediate sampleInput joint c b n q =
      -(n : ℝ) -
        (if joint then stock sampleInput c b + q else stock sampleInput c b) := by
  simp [immediate, tariff, interpolate, sampleInput, stock]

theorem customerCorrect (π : Policy sampleSize) (u : U sampleSize) :
    customerValues sampleInput π u sampleIteration.customer := by
  intro c b k
  have hd : sampleInput.discount = 0 := rfl
  simp only [hd, zero_mul, add_zero, payoff]
  constructor
  · intro n q _
    change -(n : ℝ) - stock sampleInput c b ≤ -stock sampleInput c b
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith only [hn]
  · refine ⟨0, 0, ?_, ?_⟩
    · refine ⟨Nat.zero_le _, le_rfl, ?_, ?_⟩
      · simp
      · rw [zero_add]
        exact stockBound c b
    · simp [sampleIteration]

theorem allocationScore (s : State sampleSize) (a : Allocation sampleSize) :
    allocationValue sampleIteration.customer s a =
      sampleIteration.continuation s := by
  change (∑ c : Fin 1, -stock sampleInput c (s c)) =
    -stock sampleInput 0 (s 0)
  exact Fin.sum_univ_one (fun c : Fin 1 => -stock sampleInput c (s c))

theorem gainFormula (s : State sampleSize) (a : Itinerary sampleSize) :
    gain sampleInput sampleIteration.continuation s a =
      -(a.visits 0 0 : ℝ) -
        (stock sampleInput 0 (s 0) + a.quantity 0 0) := by
  have hd : sampleInput.discount = 0 := rfl
  have hn : WholeReference.count a 0 = a.visits 0 0 :=
    Fin.sum_univ_one (a.visits 0)
  have hq : total a 0 = a.quantity 0 0 :=
    Fin.sum_univ_one (a.quantity 0)
  unfold gain
  rw [hd, zero_mul, add_zero]
  change (∑ c : Fin 1,
    immediate sampleInput true c (s c) (WholeReference.count a c) (total a c)) = _
  rw [Fin.sum_univ_one, payoff]
  simp [hn, hq]

theorem idleGain (s : State sampleSize) :
    gain sampleInput sampleIteration.continuation s zeroRoute =
      -stock sampleInput 0 (s 0) := by
  rw [gainFormula]
  simp [zeroRoute]

theorem onlyEntry {α : Type} (f g : Fin 1 → Fin 1 → α)
    (h : f 0 0 = g 0 0) : f = g := by
  funext i j
  rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]
  exact h

theorem idleOptimal (s : State sampleSize) :
    improvedOK sampleInput sampleIteration.continuation s zeroRoute := by
  refine ⟨zeroAllowed s, ?_⟩
  intro alt halt
  rw [idleGain, gainFormula]
  have hq : 0 ≤ alt.quantity 0 0 := (halt.2.1 0 0).1
  have hn : 0 ≤ (alt.visits 0 0 : ℝ) := Nat.cast_nonneg _
  constructor
  · linarith only [hn, hq]
  · intro he
    have hn' : (alt.visits 0 0 : ℝ) = 0 := by
      linarith only [hn, hq, he]
    have hv : alt.visits 0 0 = 0 := by
      exact_mod_cast hn'
    have hq' : alt.quantity 0 0 = 0 := by
      linarith only [hn, hq, he]
    have hvall : alt.visits = zeroRoute.visits :=
      onlyEntry alt.visits zeroRoute.visits hv
    have hqall : alt.quantity = zeroRoute.quantity :=
      onlyEntry alt.quantity zeroRoute.quantity hq'
    left
    simp only [lexKey, hvall, hqall]

theorem iterationCorrect (π : Policy sampleSize) (u : U sampleSize) :
    step sampleInput π u sampleIteration := by
  refine ⟨customerCorrect π u, ?_⟩
  intro s
  let z : Allocation sampleSize := fun _ => 0
  have hz : allocationOK sampleInput z := by
    change (∑ _ : Fin 1, (1 : ℝ) * ((0 : Nat) : ℝ)) ≤
      ((1 : Nat) : ℝ) * 1
    norm_num [Fin.sum_univ_one]
  refine ⟨?_, ⟨z, hz, allocationScore s z⟩, idleOptimal s⟩
  intro a _
  exact (allocationScore s a).le

theorem planFeasible :
    (model sampleSize).feasible sampleInput samplePlan := by
  intro u
  exact iterationCorrect
    (if u.val = 0 then sampleInput.policy
     else (samplePlan ⟨u.val - 1, by omega⟩).improved) u

-- Every submitted lift reports the same value at every state, whereas
-- the feasible reference plan incurs a charge precisely in the full state.
theorem constantReport (p : Parameter) (d : Input p)
    (x : (submitted p).Raw d) (u : U p) (s t : State p) :
    (submitted p).value d x u s = (submitted p).value d x u t := by
  rfl

end P0492

open P0492

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  refine PlanGraph.refOnly
    (a := model sampleSize) (b := submitted sampleSize)
    sampleInput samplePlan accepted planFeasible ?_ (h sampleSize)
  rintro ⟨y, _, _, hy⟩
  let u : U sampleSize := 0
  let s₀ : State sampleSize := fun _ => false
  let s₁ : State sampleSize := fun _ => true
  have hc := constantReport sampleSize sampleInput y u s₀ s₁
  rw [hy] at hc
  change gain sampleInput sampleIteration.continuation s₀ zeroRoute =
    gain sampleInput sampleIteration.continuation s₁ zeroRoute at hc
  rw [idleGain, idleGain] at hc
  change -(0 : ℝ) = -(1 : ℝ) at hc
  norm_num at hc

#print axioms verified
