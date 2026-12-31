"""Separate an empty one-hot support from the required base partition.

A zero-demand path with identity transitions has a feasible allocation
when the number of additional partitions is zero. The service loss is
the supremum of partial sums bounded by a geometric series.
"""
from whole import solver_conjunct


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin",
           "Mathlib.Tactic.NormNum",
           "Mathlib.Tactic.Linarith",
           "Mathlib.Tactic.Positivity",
           "Mathlib.Data.Real.Archimedean")


def _path(compiled):
    return solver_conjunct.projection(compiled.get("feasible", ""), r"\.extraPartitions\b")


def applicable(reference, compiled):
    return (compiled.get("observe") == "x"
            and all(t in reference for t in ("abbrev Bucket", "Fin (p.extraPartitions+1)",
                                              "def popBound", "def logCoefficient", "def envelope",
                                              "def transitions", "def stochastic", "def careCost"))
            and all(t in compiled.get("feasible", "") for t in ("∑", "∃", ".extraPartitions"))
            and _path(compiled) is not None)


def source(reference, compiled):
    if not applicable(reference, compiled):
        raise ValueError("expected partition weights on the public queueing model")
    return _PROOF.replace("@path@", _path(compiled))


_PROOF = """
open WholeReference
open scoped BigOperators
private abbrev point : GParam := ⟨1,0⟩

private def seq (k : Nat) : ℝ := ∑ n ∈ Finset.range k, (1/2:ℝ)^(n+1)/(n+1:ℝ)
private theorem bound (k : Nat) : seq k ≤ 1-(1/2:ℝ)^k := by
  induction k with
  | zero => simp [seq]
  | succ n ih =>
    have h : (1/2:ℝ)^(n+1)/(n+1:ℝ) ≤ (1/2:ℝ)^(n+1) :=
      div_le_self (by positivity) (by simp)
    unfold seq at *
    rw [Finset.sum_range_succ]
    rw [pow_succ] at h ⊢
    linarith
private theorem lub : logCoefficient (1/2) (sSup (Set.range seq)) := by
  apply isLUB_csSup (Set.range_nonempty seq)
  refine ⟨1,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (bound n).trans (sub_le_self _ (by positivity))

private def stay : Risk → Health → Health → ℝ := fun _ i j => if j = i then 1 else 0
private theorem st : stochastic stay := by
  intro r i
  refine ⟨by simp [stay],?_,?_⟩
  · intro j
    unfold stay
    split <;> simp
  · rintro rfl
    simp [stay]
private def data : Input point where
  utility := fun _ => 0
  initial := fun _ _ _ => 0
  arrival := fun _ _ _ => 0
  untreated := stay
  treated := stay
  alpha := 1
  beta := 1
  treatmentShare := fun _ => 0
  screeningCost := fun _ => 0
  stateCost := fun _ _ => 0
  wage := fun _ => 0
  budget := fun _ => 0
  applies := fun _ _ => false
  resource := fun _ _ => 1
  perService := fun _ _ => 1
  serviceProbability := fun _ => 1/2
  serviceStandard := fun _ => 1
  logLoss := fun _ => sSup (Set.range seq)
  monitoringWork := fun _ => 0
  treatmentWork := fun _ => 0
  bigM := 1
private def plan : Decision point where
  population := fun _ _ _ _ => 0
  results := fun _ _ _ => 0
  newCare := fun _ _ _ => 0
  proxy := fun _ _ _ => 0
  screening := fun _ _ => 0
  staff := fun _ _ => 1
  partition := fun _ _ _ => 0
private theorem accepted : (gold point).accepts data := by
  exact ⟨st,st,rfl,by norm_num [data],by norm_num [data],
    fun _ => ⟨by norm_num [data],by norm_num [data],zero_lt_one,lub⟩,
    fun _ _ _ => zero_lt_one,by simp [popBound,data]⟩
private theorem valid : (gold point).feasible data plan := by
  change WholeReference.feasible data plan
  refine ⟨fun _ _ => le_rfl,fun _ _ _ => rfl,?_,fun _ _ => ⟨le_rfl,zero_le_one⟩,?_,?_,?_⟩
  · simp [plan,popBound,data]
  · intro r t i
    constructor
    · simp [transitions,plan,data]
    · intro b
      have e : b = 0 := by
        have hb : b.val < 1 := b.isLt
        apply Fin.ext
        change b.val = 0
        omega
      subst b
      simp [envelope,plan,popBound,data]
  · simp [careCost,plan,data]
  · simp [data]

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 440000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold point) (b := submitted point) data plan accepted valid ?_ (h point)
    rintro ⟨y,hy,_,_⟩
    obtain ⟨w,s,_⟩ := hy@path@ 0 0 0
    change (∑ j : Fin 0, w j) = (1:ℝ) at s
    simp at s
  | exact .unknown
#print axioms finding
#reduce finding.status
end
"""
