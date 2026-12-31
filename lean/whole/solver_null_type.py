"""A zero-mass type can still have a distinct optimal observable policy.

Under the endpoint prior the opponent charges zero almost surely. The
one-unit type may charge one because every price yields at most zero.
Verify posterior consistency on all measurable sets and optimality,
including deviations and continuation histories, before comparing laws.
"""


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "x"
            and all(t in reference for t in ("def sale ", "def afterSale ", "def firstReturn ",
                                             "def consistent ", "def continuationOptimal ", "def interim ",
                                             "structure Strategies", "abbrev Parameter := Unit"))
            and all(t in rows for t in (".first", "Measure.dirac d", "∀")))


def profile(reference, compiled):
    return "zero-mass-type" if applicable(reference, compiled) else None


def trial(reference, compiled, index=0):
    if type(index) is not int or index < 0 or not applicable(reference, compiled):
        raise ValueError("invalid zero-mass-type probe")
    return _TRIAL.replace("Trial0", f"Trial{index}")


_TRIAL = """namespace Trial0
open WholeReference MeasureTheory
private def x0 : Strategies := ⟨fun _ c => Measure.dirac (if c then 1 else 0),
   fun _ _ _ _ => Measure.dirac 0,fun _ _ => 0⟩

private theorem bound (p : ℝ) : p * sale p 0 ≤ 0 := by
  unfold sale
  split
  · simp
  · split
    · next h => simpa using h.le
    · split
      · next h => simp [h]
      · simp
private theorem future (i : Firm) (c t : Short) (p q : ℝ) (w : Winner) :
    afterSale x0 i c t p q w = 0 := by
  simp [afterSale,secondValue,returnAt,x0,monopoly]
private theorem gain (i : Firm) (c : Short) (p : ℝ) :
    firstReturn 0 x0 i c p = p * sale p 0 := by
  simp only [firstReturn,twoPeriods,future]
  simp [x0,mul_comm]
private theorem atPoint {p : ℝ} {f : ℝ → ℝ} : Integrable f (Measure.dirac p) := by
  apply (integrable_const (f p)).congr
  simp [Filter.EventuallyEq]
private theorem valid : (gold ()).feasible 0 x0 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact ⟨fun _ _ => by simp [x0],fun _ _ _ _ => by simp [x0],fun _ _ _ _ => measurable_const⟩
  · intro i
    refine ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩,?_⟩
    intro A _
    simp [x0]
  · intro i p q w _
    refine ⟨atPoint,?_⟩
    intro v
    simpa [competition,x0,returnAt,secondValue,monopoly] using bound v
  · exact fun _ _ _ _ _ _ _ => atPoint
  · intro i c
    refine ⟨atPoint,fun p => ⟨fun _ => atPoint,?_⟩⟩
    rw [gain,interim]
    rw [show x0.first i c = Measure.dirac (if c then 1 else 0) from rfl,integral_dirac,gain]
    refine le_trans (bound p) ?_
    cases c <;> norm_num [sale]
def sampleInput : Option (Sigma GInput) := some ⟨(),0⟩
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) :=
  some ⟨(),0,le_rfl,zero_le_one⟩
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1500000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold ()) (b := submitted ())
      0 x0 (admitted.get (by rfl)).2.property valid ?_ (h ())
    rintro ⟨y,hy,hp,_⟩
    change y = x0 at hp
    subst y
    dsimp only [submitted] at hy
    have e := congrArg (fun μ : Measure ℝ => μ {1}) (hy.2.1 false true)
    norm_num [x0,Measure.dirac_apply] at e
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome
"""
