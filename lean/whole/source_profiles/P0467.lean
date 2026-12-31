namespace PopulationClock
open QueueScaling BrownianQueue ModelJudge MeasureTheory
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Parameter}

/-- n indexes the physical system n+1. The reconstructed population
    must be a natural number before any dynamics may be checked. -/
def population (d : Input p) (n : Nat) (i : I p) : ℝ :=
  load d i * ((n:ℝ)+1) + d.initial i * ((n:ℝ)+1)^beta d

def admissible (d : Input p) (n : Nat) (i : I p) : Prop :=
  ∃ m : Nat, population d n i = m

theorem localTest (d : Input p) (n : Nat) (i : I p) (m : Nat) :
    population d n i = m ↔
    ((m:ℝ) - load d i * ((n:ℝ)+1)) / ((n:ℝ)+1)^beta d = d.initial i := by
  have pos : 0 < ((n:ℝ)+1)^beta d := by positivity
  rw [div_eq_iff pos.ne']
  unfold population
  constructor <;> intro h <;> linarith

theorem allSystems (d : Input p) :
    (∀ n i, admissible d n i) ↔ initialCounts d := by
  constructor
  · intro h
    unfold admissible at h
    choose N hN using h
    exact ⟨N, fun n i => (localTest d n i _).mp (hN n i)⟩
  · rintro ⟨N,h⟩ n i
    exact ⟨N n i,(localTest d n i _).mpr (h n i)⟩

/-- A finite check is useful for a negative result only. Quantifying
    over all finite cutoffs is equivalent to the infinite condition. -/
def checkThrough (d : Input p) (cutoff : Nat) : Prop :=
  ∀ n, n < cutoff → ∀ i, admissible d n i

theorem allWindows (d : Input p) :
    (∀ cutoff, checkThrough d cutoff) ↔ initialCounts d := by
  rw [← allSystems]
  exact ⟨fun h n i => h (n+1) n (Nat.lt_succ_self n) i,
    fun h _ n _ i => h n i⟩

def profile (p : Parameter) : Model (Input p) (Process p) ℝ≥0∞ :=
  { WholeReference.model p with accepts := fun d =>
      (WholeReference.model p).accepts d ∧ ∀ cutoff, checkThrough d cutoff }

theorem full (p : Parameter) : Equivalent (profile p) (manuscript p) := by
  have same : profile p = withCounts p := by
    unfold profile withCounts
    have e : (fun d : Input p => (WholeReference.model p).accepts d ∧ ∀ n, checkThrough d n)
        = (fun d : Input p => (WholeReference.model p).accepts d ∧ initialCounts d) := by
      funext d
      exact propext (and_congr Iff.rfl (allWindows d))
    rw [e]
  rw [same]
  exact compatibleReference p

theorem firstFailure (d : Input p) (i : I p) :
    ¬ checkThrough (halfPerson d) 1 := by
  intro h
  obtain ⟨m,hm⟩ := h 0 (by decide) i
  have key := (localTest (halfPerson d) 0 i m).mp hm
  simp [halfPerson,load,avg] at key
  have bad : (m:ℝ) = 1/2 := by simpa only [one_div] using key
  rcases Nat.eq_zero_or_pos m with hz|hp
  · norm_num [hz] at bad
  · have one : (1:ℝ) ≤ m := by exact_mod_cast hp
    linarith

theorem reject {d : Input p} {n : Nat} (h : ¬ checkThrough d n) :
    ¬ (profile p).accepts d ∧ ¬ (manuscript p).accepts d := by
  have fail : ¬ (profile p).accepts d := fun g => h (g.2 n)
  exact ⟨fail,fun g => fail (((full p).2.1 d).mpr g)⟩

theorem naturalStart (d : Input p) (a : I p → Nat)
    (h : ∀ i, load d i = a i) (z : ∀ i, d.initial i = 0) :
    ∀ cutoff, checkThrough d cutoff := by
  intro _ n _ i
  refine ⟨a i * (n+1),?_⟩
  simp [population,h,z]
end
end PopulationClock
#print axioms PopulationClock.localTest
#print axioms PopulationClock.allWindows
#print axioms PopulationClock.firstFailure
#print axioms PopulationClock.reject
#print axioms PopulationClock.naturalStart
#print axioms PopulationClock.full
