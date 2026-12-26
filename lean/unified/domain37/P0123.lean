set_option autoImplicit false
set_option maxRecDepth 6600
set_option maxHeartbeats 5500000
noncomputable section
namespace Domain37
open WholeReference Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable

-- One train, three stations, four minutes, a single passenger group.
-- A one-minute empty trip can reposition the endpoint's vehicle at
-- station 1 before the group departs. Timetable travel is strictly positive.
abbrev k : GParam := ⟨1,1,4,1,fun _ => 1,0⟩
def record (a b : Station k) (t : Minute k) : Bool :=
  decide ((a = 2 ∧ b = 1 ∧ t = 1) ∨ (a = 1 ∧ b = 2 ∧ t = 2))

def sample : Input k where
  probability := fun _ => 1
  origin := fun _ _ => 1
  destination := fun _ _ => 2
  arrives := fun _ _ => 3
  riders := fun _ _ => 1
  baseline := fun _ => 1
  adjustmentLow := fun _ => 0
  adjustmentHigh := fun _ => 0
  dwellLow := fun _ _ => 0
  dwellHigh := fun _ _ => 0
  travel := fun _ _ => 1
  acceleration := fun _ _ => 0
  deceleration := fun _ _ => 0
  headway := 1
  directArc := record
  directTime := fun _ _ _ => 1
  capacity := 1
  inventory := fun _ => 0
  inventoryLimit := fun _ => 1
  scheduledCost := fun _ _ => 1
  directCost := fun _ _ _ => 1
  passengerWeight := 1
  operatingWeight := 1
  timeValue := 1
  waitingWeight := 2
  ridingWeight := 1

def trainTime : Train k → Station k → Minute k := fun _ s => Fin.castSucc s
def plan : Plan k :=
  ⟨⟨fun _ _ => true, trainTime, trainTime⟩,fun _ =>
    ⟨fun _ _ => 0,fun a b t => if record a b t then some 0 else none,fun _ => .inr 2⟩⟩

theorem accepted : (model k).accepts sample := by
  norm_num [model,k,sample,Scenario,Fin.sum_univ_succ]
  decide

theorem fixedTime (x : Timetable k) (h : timetableOk sample x) :
    x.arrival 0 1 = 1 ∧ x.departure 0 1 = 1 := by
  obtain ⟨lo,hi,_⟩ := h.1 0
  norm_num [sample,clock] at lo hi
  have start : (x.arrival 0 0).val = 0 := by omega
  have wait (v : Station k) : (x.departure 0 v).val = (x.arrival 0 v).val := by
    have a := h.2.1 0 v
    norm_num [sample,clockEq] at a
    exact Nat.le_antisymm a.2 a.1
  have path := h.2.2.1 0 0 1 rfl
  norm_num [clockEq, sample, wait, start] at path
  have eq : ((x.arrival 0 1).val : ℝ) = 1 := by linarith
  have a : (x.arrival 0 1).val = 1 := by exact_mod_cast eq
  exact ⟨Fin.ext a, Fin.ext ((wait 1).trans a)⟩

theorem orderedTime (x : Timetable k) (h : timetableOk sample x) :
    ∀ i (u v : Station k), u.val + 1 = v.val →
      (clock (x.departure i u) : ℝ) < clock (x.arrival i v) := by
  intro i u v e
  rw [h.2.2.1 i u v e]
  simp [sample]

theorem submittedFeasible : ∃ y, (_root_.submitted k).feasible sample y := by
  have ok : timetableOk sample plan.shared := by
    norm_num [timetableOk,sample,plan,trainTime,clock,bit,k,Train,Station,Fin.forall_fin_succ]
  refine ⟨(plan,level sample plan),R15.byRecordForward sample plan ?_ ⟨ok,?_⟩⟩
  · exact fun i a b e => (orderedTime _ ok i a b e).le
  intro w
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b t
    change (if record a b t then some (0 : Size k) else none).isSome = true → record a b t = true
    split
    · exact fun _ => by assumption
    · simp
  · intro g
    constructor
    · norm_num [available,plan,sample,record,clock]
    · intro a ha ne
      rcases a with i | t
      · norm_num [available,plan,sample,trainTime,clock] at ha
      · change Sum.inr t ≠ (Sum.inr (2:Minute k) : Sum (Train k) (Minute k)) at ne
        have nt : t ≠ 2 := fun e => ne (congrArg Sum.inr e)
        norm_num [available,plan,sample,record,clock,nt,show (1:Station k) ≠ 2 by decide] at ha
  · intro i u
    norm_num [plan,sample,modules]
  · intro a b t
    simp only [sample,plan,WholeReference.Group, k, Fin.sum_univ_one]
    split
    · rename_i h
      obtain ⟨h1,h2,h3⟩ := h
      have ht := Sum.inr.inj h1
      subst a b t
      norm_num [directModules,modules,record]
    · exact Nat.zero_le _
  · intro a b t e z
    have ea : a = 0 := Fin.ext (show a.val = 0 by change b.val < 2 at z; omega)
    have eb : b = 1 := Fin.ext (show b.val = 1 by change b.val < 2 at z; omega)
    subst a b
    have ww : w=0 := Subsingleton.elim _ _
    subst w
    revert t
    decide

theorem noReference : ¬ ∃ x, (model k).feasible sample x := by
  rintro ⟨x,hx⟩
  obtain ⟨arr,dep⟩ := fixedTime x.shared hx.1
  have ok := hx.2 0
  let r := x.response 0
  have only (a b : Station k) (t : Minute k) (hs : (r.direct a b t).isSome = true) :
      a = 1 ∧ b = 2 ∧ t = 2 := by
    obtain ⟨ar,f⟩ := ok.1 a b t hs
    change record a b t = true at ar
    unfold record at ar
    rcases of_decide_eq_true ar with ⟨rfl,rfl,_⟩ | good
    · exact False.elim ((by decide : ¬ (2 : Station k) < 1) f)
    · exact good
  have chosen : (r.direct 1 2 2).isSome = true := by
    have use := (ok.2.1 0).1
    change available sample x 0 0 (r.service 0) at use
    cases e : r.service 0 with
    | inl i =>
      have ii : i = 0 := Subsingleton.elim _ _
      rw [e,ii] at use
      norm_num [available,sample,dep,clock] at use
    | inr t =>
      rw [e] at use
      have ht : (r.direct 1 2 t).isSome = true := use.1
      rwa [← (only 1 2 t ht).2.2]
  have entering (a : Station k) (t : Minute k) : directModules r a 1 t = 0 := by
    have e : r.direct a 1 t = none := by
      by_contra ne
      exact (by decide : (1 : Station k) ≠ 2) (only a 1 t ((optionActive _).mpr ne)).2.1
    simp [directModules,e]
  have leaving (a : Station k) (t : Minute k) :
      directModules r 1 a t = if a = 2 ∧ t = 2 then 1 else 0 := by
    unfold directModules
    split
    · rename_i h
      obtain ⟨rfl,rfl⟩ := h
      cases e : r.direct 1 2 2 with
      | none => simp [e] at chosen
      | some m =>
        have hm : m = 0 := Fin.eq_zero m
        simp [hm,modules]
    · rename_i h
      have e : r.direct 1 a t = none := by
        by_contra ne
        exact h (only 1 a t ((optionActive _).mpr ne)).2
      simp [e]
  have balance := (ok.2.2.2.2 0 1 2 rfl (by decide)).1
  have units (m : Size k) : modules m = 1 := by
    have hm : m = 0 := Fin.eq_zero m
    simp [hm,modules]
  unfold stock at balance
  dsimp only at balance
  dsimp only [r] at entering leaving
  have ag (i : Train k) : x.shared.arrival i 1 = 1 := by
    rw [show i = 0 from Subsingleton.elim _ _]; exact arr
  have dg (i : Train k) : x.shared.departure i 1 = 1 := by
    rw [show i = 0 from Subsingleton.elim _ _]; exact dep
  simp only [entering,leaving,units,ag,dg] at balance
  revert balance
  decide

-- The data recipe in the archive imposes more than the public input
-- predicate. For that recipe the two graphs do coincide.
theorem archiveAgreement (p : GParam) (d : GInput p)
    (ha : (model p).accepts d) (h : geometry d)
    (z : ∀ i u, d.acceleration i u = 0 ∧ d.deceleration i u = 0)
    (t : ∀ u q, 0 ≤ d.travel u q) :
    ∀ x v, PlanGraph.Reachable (model p) d x v ↔
      PlanGraph.Reachable (_root_.submitted p) d x v :=
  (archivedDomain p).2 d ⟨ha,h,z,t⟩

theorem outsideArchive : ¬ geometry sample := by
  intro h
  exact (by decide : ¬ (2 : Station k) < 1) (ordered sample accepted h 2 1 1 (by decide))

theorem separation :
    ∃ d : Input k, (model k).accepts d ∧
      (∀ u t, 0 < d.travel u t) ∧ (∀ u v t, 0 < d.directTime u v t) ∧
      (∀ x, timetableOk d x → ∀ i (u v : Station k), u.val + 1 = v.val →
          (clock (x.departure i u) : ℝ) < clock (x.arrival i v)) ∧
      (∃ y, (_root_.submitted k).feasible d y) ∧ ¬ ∃ x, (model k).feasible d x :=
  ⟨sample,accepted,by simp [sample],by simp [sample],orderedTime,submittedFeasible,noReference⟩
end Domain37
end
#print axioms Domain37.accepted
#print axioms Domain37.fixedTime
#print axioms Domain37.orderedTime
#print axioms Domain37.submittedFeasible
#print axioms Domain37.noReference
#print axioms Domain37.archiveAgreement
#print axioms Domain37.outsideArchive
#print axioms Domain37.separation
