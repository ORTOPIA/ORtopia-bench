namespace Epoch
/-- One trip, one spare, zero noise and zero passengers. At time 0 the
    spare is already at the meeting point. Only this pair of locations
    is used by the one-step model. -/
def p : GParam := ⟨1,1,Unit⟩
def d : GInput p where
  period := 2
  routeLength := 4
  speed := 1
  alightTime := 0
  operationRate := 1
  timeLeft := fun _ => 0
  sparePosition := fun _ => 2
  scheduled := fun _ => 2
  reached := fun _ _ => 2
  occupancy := fun _ _ => 0
  passengerIntegral := fun _ _ => 0
  retirementIntegral := fun _ _ _ => 0
  deadhead := fun x y => min |x-y| (4-|x-y|)
  expectation := fun f => f ()
  continuation := fun _ _ _ _ => 0
def x : GPlan p := ⟨fun _ _ => 1, fun _ => 1⟩

theorem accepted : (gold p).accepts d := by
  norm_num [gold, WholeReference.model, d,p]
theorem first : (gold p).feasible d x ∧ (submitted p).feasible d x := by
  simp only [gold, WholeReference.model, submitted]
  norm_num [d,x,p,Fin.sum_univ_one]

def duration := d.routeLength / (2*d.speed) + d.alightTime * d.occupancy () ⟨0,by decide⟩
theorem two : duration = 2 := by norm_num [duration,d]
/-- Single-spare version of equation (22); the source applies it at
    every integer t. An empty retired bus still incurs the half-loop time. -/
def update (r z : ℝ) := (1-z) * max (r - (d.period:ℝ)) 0 + z * duration
def source (r z : Nat → ℝ) := ∀ t, (z t = 0 ∨ z t = 1) ∧ r (t+d.period) = update (r t) (z t)

/-- Raw feedback, reserve and inside at period two. D = {2k}.
    The only interior step is 2k+1. -/
def stages (r z : Nat → ℝ) :=
  ∀ k : Nat, z (2*k+1) = 0 ∧
    r (2*k+2) = update (r (2*k)) (z (2*k)) ∧
    r (2*k+1) = max (r (2*k)-1) 0

def eligible (r z u : Nat → ℝ) :=
  ∀ t, (u t = 0 ∨ u t = 1) ∧ (z t = 0 ∨ z t = 1) ∧ z t ≤ u t ∧
    -(u t) < r t ∧ r t ≤ (r t + (d.period:ℝ)) * (1-u t)
def reserve (t : Nat) : ℝ := if t = 2 then 2 else if t = 3 then 1 else 0
def dispatch (t : Nat) : ℝ := if t = 0 then 1 else 0
def available (t : Nat) : ℝ := if t = 2 ∨ t = 3 then 0 else 1

theorem stepUpdate : stages reserve dispatch := by
  intro k
  by_cases a : k = 0
  · subst k; norm_num [reserve,dispatch,update,two,d]
  by_cases b : k = 1
  · subst k; norm_num [reserve,dispatch,update,two,d]
  have aux (t : Nat) (ht : 4 ≤ t) : reserve t = 0 ∧ dispatch t = 0 := by
    simp only [reserve, dispatch, if_neg (show t ≠ 2 by omega),
      if_neg (show t ≠ 3 by omega), if_neg (show t ≠ 0 by omega), and_self]
  rw [(aux (2*k+1) (by omega)).2,(aux (2*k+2) (by omega)).1,
      (aux (2*k) (by omega)).1,(aux (2*k) (by omega)).2,(aux (2*k+1) (by omega)).1]
  norm_num [update,d]

theorem flags : eligible reserve dispatch available := by
  intro t
  by_cases a : t = 2
  · subst t; norm_num [reserve,dispatch,available,d]
  by_cases b : t = 3
  · subst t; norm_num [reserve,dispatch,available,d]
  by_cases c : t = 0
  · subst t; norm_num [reserve,dispatch,available,d]
  norm_num [reserve,dispatch,available,a,b,c,d]

/-- This rules out even a different binary action at time one.
    The source can reach only 0 or 2 from r(1)=0, never 1. -/
theorem impossible (z : Nat → ℝ) : ¬ source reserve z := by
  intro h
  obtain ⟨hz,hr⟩ := h 1
  rcases hz with hz|hz <;> norm_num [reserve,update,two,hz,d] at hr

/-- Stronger, the disagreement depends only on the initial dispatch
    and the submitted three-step equations, not how later actions are chosen. -/
theorem mismatch (r z : Nat → ℝ) (start : r 0 = 0) (go : z 0 = 1)
    (h : stages r z) : r 1 = 0 ∧ r 3 = 1 ∧ ¬ ∃ q, source r q := by
  have a : r 1 = 0 := by
    have step := (h 0).2.2
    norm_num [start] at step
    exact step
  have b : r 2 = 2 := by
    have step := (h 0).2.1
    norm_num [update,two,start,go] at step
    exact step
  have c : r 3 = 1 := by
    have step := (h 1).2.2
    norm_num [b] at step
    exact step
  refine ⟨a,c,?_⟩
  rintro ⟨q,hq⟩
  obtain ⟨hz,hr⟩ := hq 1
  change r 3 = _ at hr
  rcases hz with hz|hz <;> norm_num [c,update,two,hz,a] at hr
end Epoch

/-- Only the public first step is linked to this submission. The recurrences
    above are independent mathematical examples. No separation of submitted
    constraints follows from comparing those recurrences. -/
theorem effective :
    (gold Epoch.p).accepts Epoch.d ∧
    (gold Epoch.p).feasible Epoch.d Epoch.x ∧
    (submitted Epoch.p).feasible Epoch.d Epoch.x ∧
    (gold Epoch.p).observe Epoch.d Epoch.x = (submitted Epoch.p).observe Epoch.d Epoch.x :=
  ⟨Epoch.accepted, Epoch.first.1, Epoch.first.2, rfl⟩
end
#print axioms effective
