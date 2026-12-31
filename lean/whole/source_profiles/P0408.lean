namespace FlightConditions
open WholeReference LockerDomains ModelJudge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Parameter}

/-- Each switch tests a distinct domain assumption. They never modify a
    task, flight, charge, capacity or empty-leg count. -/
structure Assumptions where
  differentSites : Bool
  futureRelease : Bool
  positiveDistances : Bool

def unrestricted : Assumptions := ⟨false,false,false⟩
def manuscript : Assumptions := ⟨true,true,true⟩

def permits (a : Assumptions) (d : Input p) :=
  (a.differentSites = true → ∀ k, d.origin k ≠ d.destination k) ∧
  (a.futureRelease = true → ∀ k, 0 ≤ d.release k) ∧
  (a.positiveDistances = true → ∀ i j, i ≠ j → 0 < d.distance i j)

def profile (p : Parameter) (a : Assumptions) :
    Model (Input p) (Plan p) (Value p) :=
  { model p with accepts := fun d => (model p).accepts d ∧ permits a d }

theorem allThree (d : Input p) : permits manuscript d ↔ declared d := by
  constructor
  · rintro ⟨h,r,t⟩
    exact ⟨fun k => ⟨h rfl k,r rfl k⟩,t rfl⟩
  · rintro ⟨h,t⟩
    exact ⟨fun _ k => (h k).1,fun _ k => (h k).2,fun _ => t⟩

theorem graph (a : Assumptions) (d : Input p) (x : Plan p) (v : ℝ) :
    Attains (profile p a) d x v ↔ Attains (model p) d x v ∧ permits a d := by
  constructor
  · rintro ⟨⟨hd,k⟩,s,hs,hx,hv⟩
    exact ⟨⟨hd,s,hs,hx,hv⟩,k⟩
  · rintro ⟨⟨hd,s,hs,hx,hv⟩,k⟩
    exact ⟨⟨hd,k⟩,s,hs,hx,hv⟩

theorem public (p : Parameter) : Equivalent (model p) (profile p unrestricted) := by
  refine ⟨rfl,?_,?_⟩
  · intro d
    change _ ↔ _ ∧ permits unrestricted d
    simp [permits,unrestricted]
  · intro d x v
    rw [graph]
    simp [permits,unrestricted]

theorem isolate (a : Assumptions) :
    ((profile q a).accepts (route 0 0 1) ↔ a.differentSites = false) ∧
    ((profile q a).accepts (route 1 (-1) 1) ↔ a.futureRelease = false) ∧
    ((profile q a).accepts (route 1 0 0) ↔ a.positiveDistances = false) := by
  have h (i j : Fin q.sites) (e : i ≠ j) : 0 < (route 0 0 1).distance i j := by
    simp [route,e]
  constructor
  · constructor
    · intro x
      cases he : a.differentSites
      · rfl
      · exact False.elim ((x.2.1 he 0) rfl)
    · intro e
      exact ⟨sourceDifference.1,fun k => by simp [e] at k,
        fun _ _ => le_rfl,fun _ => h⟩
  constructor
  · constructor
    · intro x
      cases he : a.futureRelease
      · rfl
      · have bad := x.2.2.1 he 0
        norm_num [route] at bad
    · intro e
      exact ⟨priorRelease.1,fun _ _ => (by decide : (0:Fin 2) ≠ 1),
        fun k => by simp [e] at k, fun _ => h⟩
  · constructor
    · intro x
      cases he : a.positiveDistances
      · rfl
      · have bad := x.2.2.2 he 0 1 (by decide)
        norm_num [route] at bad
    · intro e
      exact ⟨zeroDistance.1,fun _ _ => (by decide : (0:Fin 2) ≠ 1),
        fun _ _ => le_rfl,fun k => by simp [e] at k⟩

/-- Positive travel time suffices for strict temporal progress on
    both kinds of flight, even when loadTime is zero. -/
theorem progress {d : Input p} (hd : (profile p manuscript).accepts d)
    {i : Fin p.sites} {t : ℝ} {L : List (Flight p)} (h : legalSchedule d i t L)
    {f : Flight p} (hf : f ∈ L) : f.ready < arrive d f + handle d f := by
  have ok := (allThree d).mp hd.2
  induction L generalizing i t with
  | nil => simp at hf
  | cons e rest ih =>
    rw [legalSchedule] at h
    rcases List.mem_cons.mp hf with rfl|later
    · have distinct : f.startSite ≠ f.endSite := by
        have leg := h.2.2.1
        cases htask : f.task with
        | none =>
          rw [htask] at leg
          exact leg.1
        | some k =>
          rw [htask] at leg
          exact fun eq => (ok.1 k).1 (leg.1.trans (eq.trans leg.2.1.symm))
      have length := ok.2 _ _ distinct
      have extra : 0 ≤ handle d f := by
        unfold handle
        split
        · exact hd.1.2.1
        · exact le_rfl
      have fly : 0 < 1000*d.distance f.startSite f.endSite / d.speed :=
        div_pos (mul_pos (by norm_num) length) hd.1.1
      unfold arrive depart
      linarith only [extra,fly]
    · exact ih h.2.2.2 later
end
end FlightConditions
#print axioms FlightConditions.allThree
#print axioms FlightConditions.graph
#print axioms FlightConditions.public
#print axioms FlightConditions.isolate
#print axioms FlightConditions.progress
