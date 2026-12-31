namespace IssueAnchor
open WholeReference ModelJudge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

/-- Feed the old anchor and old clock into the public transit function.
    The <= in advance consumes all stops completing at the issue instant. -/
def atCall {p : Parameter} (d : Input p) (h : H p) (v : V p) : Anchor p :=
  let a := d.initial v
  advance d h v a.position a.aboard a.pending (d.issue h - d.oldClock v 0)

def checkedStates {p : Parameter} (d : Input p) (x : Decision p) (h : H p) (v : V p) : Prop :=
  let start := x.before h v
  (match d.parent h with
   | none => start = atCall d h v
   | some a => let prev := x.before a v
               start = advance d a v prev.position prev.aboard (x.issued a v) (d.issue h-d.issue a)) ∧
  (if v=x.vehicle h then
     1 ≤ x.pickRank h ∧ x.pickRank h < x.dropRank h ∧ x.dropRank h ≤ start.pending.length+2 ∧
       x.issued h v = inserted start.pending (x.pickRank h) (x.dropRank h) (d.request h)
   else x.issued h v=start.pending) ∧ legal (d.capacity v) start.aboard (x.issued h v)


def fromOld (p : Parameter) : Model (Input p) (Plan p) (Value p) :=
  { model p with
    feasible := fun d x => (∀ h v, checkedStates d x h v) ∧
      ∀ h k, (path d p.extraDepth h).map (fun a => (d.issue a,d.request a)) =
        (path d p.extraDepth k).map (fun a => (d.issue a,d.request a)) →
        x.vehicle h=x.vehicle k ∧ x.pickRank h=x.pickRank k ∧ x.dropRank h=x.dropRank k }

/-- The prior clock must not be later than the root issue. The legacy
    contract is left intact for clients supplying already advanced anchors. -/
def clockOK {p : Parameter} (d : Input p) :=
  ∀ h, d.parent h = none → ∀ v, d.oldClock v 0 ≤ d.issue h

def atIssue (p : Parameter) : Model (Input p) (Plan p) (Value p) :=
  { fromOld p with accepts := fun d => (model p).accepts d ∧ clockOK d }

variable {s : Parameter}

theorem sameRow (d : Input s) (x : Decision s) (h : H s) (v : V s)
    (idle : d.parent h = none → atCall d h v = d.initial v) :
    checkedStates d x h v ↔ states d x h v := by
  cases he : d.parent h with
  | none => simp only [checkedStates,states,he,idle he]
  | some a => simp only [checkedStates,states,he]

theorem sameFeasible (d : Input s) (x : Decision s)
    (idle : ∀ h, d.parent h = none → ∀ v, atCall d h v = d.initial v) :
    (atIssue s).feasible d x ↔ (model s).feasible d x := by
  exact and_congr (forall_congr' fun h => forall_congr' fun v =>
    sameRow d x h v (fun e => idle h e v)) Iff.rfl

theorem unchanged (d : Input s) (hc : clockOK d)
    (idle : ∀ h, d.parent h = none → ∀ v, atCall d h v = d.initial v)
    (a : Plan s) (z : ℝ) :
    Attains (atIssue s) d a z ↔ Attains (model s) d a z := by
  constructor
  · rintro ⟨⟨hd,_⟩,x,hx,obs,cost⟩
    exact ⟨hd,x,(sameFeasible d x idle).mp hx,obs,cost⟩
  · rintro ⟨hd,x,hx,obs,cost⟩
    exact ⟨⟨hd,hc⟩,x,(sameFeasible d x idle).mpr hx,obs,cost⟩

open RootClock
def immediate : Decision p where
  vehicle := fun _ => 0
  pickRank := fun _ => 1
  dropRank := fun _ => 2
  before := fun _ _ => ready
  issued := fun _ _ => [(1,true),(1,false)]

theorem issuedNow : Attains (atIssue p) d immediate.toPlan 2 := by
  have call (h : H p) (v : V p) : atCall d h v = ready := by
    have hh : h = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h.isLt))
    have hv : v = 0 := Subsingleton.elim ..
    subst h; subst v
    exact completesNow
  refine ⟨⟨inputOK,fun _ _ _ => le_rfl⟩,immediate,
    ⟨?_,fun _ _ _ => ⟨rfl,rfl,rfl⟩⟩,rfl,?_⟩
  · intro h v
    have hv : v = 0 := Subsingleton.elim ..
    simp only [checkedStates,call]
    simp [immediate,d,hv,ready,legal,afterStop,inserted]
  · change (model p).value d immediate = 2
    dsimp only [model]
    rw [charges.1]
    norm_num [p,d,cost,immediate,ready,atOrigin,drive,charge,afterStop]

theorem priorRejected : ¬ Equivalent (model p) (atIssue p) := by
  apply gap
  intro x hx
  change Decision p at x
  have h := (hx.1 0 (x.vehicle 0))
  have start : x.before 0 (x.vehicle 0) = atCall d 0 (x.vehicle 0) := h.1
  have e : x.vehicle 0 = 0 := Subsingleton.elim ..
  have bound : x.dropRank 0 ≤ (x.before 0 (x.vehicle 0)).pending.length + 2 := by
    have z := h.2.1
    rw [if_pos rfl] at z
    exact z.2.2.1
  rw [start,e] at bound
  exact bound
end
end IssueAnchor
#print axioms IssueAnchor.sameRow
#print axioms IssueAnchor.unchanged
#print axioms IssueAnchor.issuedNow
#print axioms IssueAnchor.priorRejected
