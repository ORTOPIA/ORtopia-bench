import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option autoImplicit false

noncomputable section

namespace CaseP0452

open CompleteCareAction
open scoped BigOperators

-- One kind, one region and one day, with one certain referral and zero costs.
abbrev dims : Parameter := ⟨1, 1, 0, fun _ => 0⟩

def patient : State dims where
  caseload := fun _ _ _ _ => 0
  referrals := fun _ _ => 1

def book : Action dims where
  reject := fun _ _ => 0
  divert := fun _ _ => 1
  assign := fun _ _ _ => 1
  precedes := fun _ _ => false
  select := fun _ => false
  accumulated := fun _ => 0
  travel := 0
  tour := 0
  overtime := 0

def mass (n : ℕ) : ℝ := if n = 1 then 1 else 0

def sampleInput : Input dims where
  gap := fun _ => 1
  waitDays := fun _ => 1
  xbound := fun _ _ _ _ => 0
  ybound := fun _ _ => 1
  observed := patient
  service := fun _ => 0
  zeroMass := fun _ => 1
  visitMass := fun _ _ => 0
  referralMass := fun _ _ => mass
  drive := fun _ _ => 0
  maxShift := 0
  maxOvertime := 0
  bigM := 1
  rejectWeight := 0
  divertWeight := 0
  travelWeight := 0
  overtimeWeight := 0
  gamma := 0
  relevance := 0

def atom (z : Pair dims) : ℝ := by
  classical
  exact if z = (patient, book) then 1 else 0

def freePrices : Prices dims where
  base := 0
  scheduled := fun _ _ _ _ => 0
  referrals := fun _ _ => 0

def chosen : Result dims := ⟨atom, freePrices, book⟩

private theorem pointSum {α : Type} (a : α) (f : α → ℝ) (r : ℝ)
    (ha : f a = r) (hz : ∀ b, b ≠ a → f b = 0) :
    HasSum f r := by
  rw [← ha]
  exact hasSum_single a hz

private theorem massSum : HasSum mass 1 := by
  refine pointSum 1 mass 1 ?_ ?_
  · simp [mass]
  · intro n hn
    simp [mass, hn]

private theorem momentSum :
    HasSum (fun n : ℕ => (n : ℝ) * mass n) 1 := by
  refine pointSum 1 (fun n : ℕ => (n : ℝ) * mass n) 1 ?_ ?_
  · simp [mass]
  · intro n hn
    simp [mass, hn]

private theorem arrivalOne (k : K dims) (l : L dims) :
    arrival sampleInput k l = 1 := by
  exact momentSum.tsum_eq

private theorem stockValid : stockOK sampleInput patient := by
  exact ⟨fun _ _ _ _ => ⟨le_rfl, fun _ => rfl⟩,
    fun _ _ => le_rfl⟩

private theorem bookValid : actOK sampleInput patient book := by
  refine ⟨?_, ?_, ?_, le_rfl, le_rfl, le_rfl, le_rfl, ?_, ?_⟩
  · intro k l
    refine ⟨?_, ?_, ?_⟩
    · change 0 + (∑ _t : Fin 1, (1 : ℕ)) = 1
      simp
    · intro t ht
      have hle : t.val + 1 ≤ 1 := t.isLt
      exact False.elim ((not_lt_of_ge hle) ht)
    · simp [today, patient, book]
  · intro l
    simp [today, patient, book, sampleInput, CompleteCareAction.bit]
  · intro i j hij
    have e : (i : Fin 1) = j := Subsingleton.elim _ _
    exact False.elim (hij e)
  · simp [book, sampleInput]
  · simp [book, sampleInput]

private theorem accepted :
    (CompleteCareAction.model dims).accepts sampleInput := by
  refine ⟨stockValid, Nat.zero_lt_succ 0, Nat.zero_lt_succ 0,
    zero_lt_one, le_rfl, le_rfl, fun _ _ => le_rfl,
    ⟨0, ?_⟩, ?_⟩
  · exact max_self (1 : ℕ)
  · intro k
    refine ⟨Nat.zero_lt_succ 0, le_rfl, Nat.zero_lt_succ 0,
      le_rfl, le_rfl, ?_, ?_, ?_⟩
    · refine ⟨(show (0 : ℝ) ≤ 1 from zero_le_one), ?_, fun _ => le_rfl⟩
      simp [sampleInput]
    · intro j hj
      have hle : j.val ≤ 0 := Nat.le_of_lt_succ j.isLt
      exact False.elim (hj (Nat.eq_zero_of_le_zero hle))
    · intro l
      refine ⟨?_, ?_, massSum.summable, massSum.tsum_eq,
        momentSum.summable⟩
      · simp [sampleInput]
      · intro n
        change 0 ≤ mass n
        by_cases hn : n = 1
        · simp [mass, hn]
        · simp [mass, hn]

private theorem atomHere : atom (patient, book) = 1 := by
  simp [atom]

private theorem atomAway (z : Pair dims) (hz : z ≠ (patient, book)) :
    atom z = 0 := by
  simp [atom, hz]

private theorem atomSum : HasSum atom 1 := by
  exact pointSum (patient, book) atom 1 atomHere atomAway

private theorem weightedSum (f : Pair dims → ℝ) :
    HasSum (fun z => atom z * f z) (f (patient, book)) := by
  refine pointSum (patient, book) (fun z => atom z * f z)
    (f (patient, book)) ?_ ?_
  · simp [atomHere]
  · intro z hz
    simp [atomAway z hz]

private theorem gammaZero : sampleInput.gamma = 0 := rfl

private theorem targetZero (t : T dims) (k : K dims) (j : J dims k) :
    target sampleInput t k j = 0 := by
  simp [target, sampleInput]

private theorem dxAt (t : T dims) (k : K dims) (l : L dims) (j : J dims k) :
    dx sampleInput (patient, book) t k l j = 0 := by
  simp [dx, gammaZero, patient]

private theorem dyAt (k : K dims) (l : L dims) :
    dy sampleInput (patient, book) k l = 1 := by
  simp [dy, gammaZero, patient]

private theorem weightsValid : weightsOK sampleInput atom := by
  refine ⟨?_, atomSum.summable,
    (weightedSum (fun z => immediate sampleInput z.2)).summable,
    ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = (patient, book)
    · subst z
      exact ⟨by simp [atomHere], fun _ => ⟨stockValid, bookValid⟩⟩
    · have hzero := atomAway z hz
      exact ⟨le_of_eq hzero.symm, fun hn => False.elim (hn hzero)⟩
  · rw [atomSum.tsum_eq, gammaZero, sub_zero, one_mul]
  · intro t k l j
    have hs := weightedSum (fun z => dx sampleInput z t k l j)
    exact ⟨hs.summable, le_of_eq ((targetZero t k j).trans
      (hs.tsum_eq.trans (dxAt t k l j)).symm)⟩
  · intro k l
    have hs := weightedSum (fun z => dy sampleInput z k l)
    exact ⟨hs.summable, le_of_eq ((arrivalOne k l).trans
      (hs.tsum_eq.trans (dyAt k l)).symm)⟩

private theorem immediateZero (a : Action dims) :
    immediate sampleInput a = 0 := by
  simp [immediate, sampleInput]

private theorem calibrationZero (b : Weights dims) :
    calibration sampleInput b = 0 := by
  simp [calibration, immediateZero]

private theorem pricesValid : pricesOK sampleInput freePrices := by
  refine ⟨fun _ _ _ _ => le_rfl, fun _ _ => le_rfl, ?_⟩
  intro s a hs ha
  simp [freePrices, immediateZero]

private theorem dualZero : dualScore sampleInput freePrices = 0 := by
  simp [dualScore, freePrices]

private theorem pricesOptimal (v : Prices dims) (hv : pricesOK sampleInput v) :
    dualScore sampleInput v ≤ dualScore sampleInput freePrices := by
  have h := hv.2.2 patient book stockValid bookValid
  rw [dualZero]
  simpa only [dualScore, targetZero, arrivalOne, gammaZero, sub_zero,
    one_mul, dxAt, dyAt, immediateZero] using h

private theorem scoreZero (a : Action dims) :
    score sampleInput freePrices a = 0 := by
  simp [score, immediateZero, gammaZero]

private theorem chosenValid :
    (CompleteCareAction.model dims).feasible sampleInput chosen := by
  refine ⟨weightsValid, ?_, pricesValid, pricesOptimal, bookValid, ?_⟩
  · intro b hb
    exact le_of_eq ((calibrationZero atom).trans (calibrationZero b).symm)
  · intro a ha
    exact le_of_eq ((scoreZero book).trans (scoreZero a).symm)

-- The submitted deadline excludes this booking, forcing its public weight to zero in every lift.
private theorem forcedZero (x : State dims → Result dims)
    (hx : (submitted dims).feasible sampleInput x) :
    (x sampleInput.observed).weights (patient, book) = 0 := by
  apply (hx.2.2.2.2.2.1 patient book).2
  intro h
  have hstop := ((h.2.1 0 0).2.2.1 0).2
  have impossible : (1 : ℕ) = 0 := hstop (Nat.le_refl 1)
  exact Nat.succ_ne_zero 0 impossible

theorem separation :
    ¬ PlanGraph.Equivalent (WholeReference.model dims) (submitted dims) := by
  refine PlanGraph.refOnly (a := WholeReference.model dims)
    (b := submitted dims) sampleInput chosen accepted chosenValid ?_
  rintro ⟨x, hx, hp, _⟩
  have he := congrArg (fun r : Result dims => r.weights (patient, book)) hp
  have hz : atom (patient, book) = 0 :=
    he.symm.trans (forcedZero x hx)
  exact one_ne_zero (atomHere.symm.trans hz)

end CaseP0452

end

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  exact CaseP0452.separation (h CaseP0452.dims)

#print axioms verified
