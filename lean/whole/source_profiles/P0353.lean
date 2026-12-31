namespace DedicatedRows
open WholeReference IncompatibleTrains ModelJudge Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 4200000
variable {p : Parameter}

/-- Extra route witnesses live only in slots where the old table had
    structural zeroes. They cannot change loads, service, dispatches or
    the published route of a train on its own OD pair. -/
def extend (d : Input p) (x y : Plan p) : Plan p :=
  { x with
    visits := fun w f => if d.belongs w f then x.visits w f else y.visits w f
    arc := fun w f => if d.belongs w f then x.arc w f else y.arc w f
    sequence := fun w f => if d.belongs w f then x.sequence w f else y.sequence w f }

theorem visible (d : Input p) (x y : Plan p) (w : Fin p.od) (f : Fin p.train)
    (h : d.belongs w f = true) :
    (extend d x y).visits w f = x.visits w f ∧
    (extend d x y).arc w f = x.arc w f ∧
    (extend d x y).sequence w f = x.sequence w f := by
  simp [extend,h]

/-- All dedicated rows are quantified independently of compatibility.
    The universal row mask is private to route tests. Train data,
    cost, OD eligibility, capacities and the objective use the real mask. -/
def routeTests (d : Input p) (z : Plan p) : Prop :=
  let scope := {d with belongs := fun _ _ => true}
  sourceRows d z ∧ incomingVisit p scope z ∧ outgoingVisit p scope z ∧
  stationOrder p scope z ∧ orderDomain p scope z ∧ routeDomains p scope z ∧
  ∀ w f k i j, d.mode f = 3 → ¬ arcDomain d i j → z.arc w f k i j = 0

def profile (p : Parameter) : Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p × Plan p
  accepts := (model p).accepts
  feasible := fun d pair => (model p).feasible d pair.1 ∧
    routeTests d (extend d pair.1 pair.2)
  observe := fun _ pair => pair.1
  value := fun d pair => (model p).value d pair.1
  sense := .max

theorem exactGraph (d : Input p) (x : Plan p) (v : ℝ) :
    Attains (profile p) d x v ↔ Attains (model p) d x v ∧
      ∃ y : Plan p, routeTests d (extend d x y) := by
  constructor
  · rintro ⟨hd,⟨z,y⟩,⟨hz,hr⟩,he,hv⟩
    change z = x at he
    subst z
    exact ⟨⟨hd,x,hz,rfl,hv⟩,y,hr⟩
  · rintro ⟨⟨hd,z,hz,he,hv⟩,y,hr⟩
    change z = x at he
    subst z
    exact ⟨hd,(x,y),⟨hz,hr⟩,rfl,hv⟩

theorem impossibleLate (v : ℝ) : ¬ Attains (profile q) rail schedule v := by
  intro h
  obtain ⟨_,y,hy⟩ := (exactGraph rail schedule v).mp h
  exact sourceDifference.2.2 ⟨extend rail schedule y,hy.1,rfl⟩

/-- For arbitrary published schedules, a missing hidden route is
    detected by the departure check even without enumerating routes. -/
theorem deadlineCut (x : Plan q) (v : ℝ) (ok : Attains (profile q) rail x v) :
    x.departure 0 ≤ 0 := by
  obtain ⟨_,y,hy⟩ := (exactGraph rail x v).mp ok
  exact tooLate (extend rail x y) hy.1
end
end DedicatedRows
#print axioms DedicatedRows.visible
#print axioms DedicatedRows.exactGraph
#print axioms DedicatedRows.impossibleLate
#print axioms DedicatedRows.deadlineCut
