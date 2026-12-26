import Mathlib
noncomputable section
namespace P0270Audit

/- Reference lines 9–28, 36–67. Two idle buses, one trip each, two stops
distance 6. Two identical new passengers 1 → 2 (one seat each). Assignment
and unit capacities force exactly one group per bus; activation of both
trips follows. Label each identical passenger by the bus to which assigned.
No other trips, moving buses, dwelling buses or onboard riders. Load (1,0);
passenger origin/destination times are exactly the assigned station arrivals.
Current and requested time = 10, past terminus 1, turnaround 1, start window
5, dwell cap 2, boarding/alighting 1, M=100. A trip costs 1; all weights 1.
-/
structure Trip where
  a : ℝ   -- arrival at first stop
  d : ℝ   -- departure from first stop
  b : ℝ   -- arrival at second stop
  f : ℝ   -- departure from second stop

def stopRules (p : Trip) (psi : ℝ) : Prop :=
  10 ≤ p.a ∧ p.a ≤ 10+5 ∧ 1+1 ≤ p.a ∧
  0 ≤ p.a-10 ∧ p.a-10 ≤ psi ∧
  1 ≤ p.d-p.a ∧ p.d-p.a ≤ 2 ∧ p.d-p.a ≤ 100 ∧
  1 ≤ p.f-p.b ∧ p.f-p.b ≤ 2 ∧ p.f-p.b ≤ 100 ∧
  0 ≤ p.b ∧ |p.a-p.b| ≤ 100 ∧ |p.b-p.a| ≤ 100

-- The four relaxed inequalities for a passenger on the other bus.
def crossLinks (p q : Trip) : Prop :=
  |p.a-q.a| ≤ 100 ∧ |p.a-q.b| ≤ 200 ∧
  |p.b-q.a| ≤ 200 ∧ |p.b-q.b| ≤ 100

def travel (lo hi : ℝ) (p : Trip) : Prop :=
  6 / hi ≤ p.b-p.d ∧ p.b-p.d ≤ 6 / lo

def feasible (l u l' u' : ℝ) (p q : Trip) (psi : ℝ) : Prop :=
  stopRules p psi ∧ stopRules q psi ∧ crossLinks p q ∧ crossLinks q p ∧
  travel l u p ∧ travel l' u' q

def cost (p q : Trip) :=
  (p.a - 10 + (q.a - 10)) + ((p.b-p.a)+(q.b-q.a)) + (1+1)

def optimal (l u l' u' : ℝ) (p q : Trip) (psi : ℝ) : Prop :=
  feasible l u l' u' p q psi ∧
  ∀ m n r, feasible l u l' u' m n r → cost p q ≤ cost m n

def slow : Trip := ⟨10,11,14,15⟩
def fast : Trip := ⟨10,11,12,13⟩

-- The reference optimum is lost for *every* common pair of speeds.
theorem commonSpeedChangesOptimum :
    optimal 1 2 3 6 slow fast 0 ∧
    ∀ l u : ℝ, ¬optimal l u l u slow fast 0 := by
  constructor
  · constructor
    · norm_num [feasible,stopRules,crossLinks,travel,slow,fast,abs_of_neg,abs_of_pos]
    · rintro m n r ⟨hm, hn, _, _, tm, tn⟩
      have hma := hm.1
      have hna := hn.1
      have hmd := hm.2.2.2.2.2.1
      have hnd := hn.2.2.2.2.2.1
      have hmt := tm.1
      have hnt := tn.1
      norm_num [cost,slow,fast] at *
      linarith
  · intro l u h
    have hfast := h.1.2.2.2.2.2
    have hf : feasible l u l u fast fast 0 := by
      refine ⟨h.1.2.1, h.1.2.1, ?_, ?_, hfast, hfast⟩ <;>
        norm_num [crossLinks,fast,abs_of_neg,abs_of_pos]
    have hlt : cost fast fast < cost slow fast := by norm_num [cost,slow,fast]
    exact (not_le.mpr hlt) (h.2 fast fast 0 hf)

end P0270Audit
#print axioms P0270Audit.commonSpeedChangesOptimum
