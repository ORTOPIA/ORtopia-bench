import Source
import Fragment
import PlanGraph

/- P0353. Pull the entire compiled source graph back along a relabelling
   of the four business axes. Zero the inactive coordinates of a public
   observation, never those of the manuscript used to compute its value. -/
namespace Rail353
open WholeReference FiniteP0353
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4500
noncomputable section

def labels (n : ℕ) : Finset ℤ :=
  Finset.univ.image (fun i : Fin n => (i.val : ℤ))

def tag (n : ℕ) : Fin n ≃ ↥(labels n) :=
  Equiv.ofBijective
    (fun i => ⟨(i.val : ℤ), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    (by
      constructor
      · intro a b hab
        apply Fin.val_injective
        exact Nat.cast_injective (R := ℤ) (congrArg Subtype.val hab)
      · rintro ⟨v,hv⟩
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
        exact ⟨i, Subtype.ext hi⟩)

def axes (p : Parameter) : Axes :=
  ⟨labels p.od, labels p.train, labels p.cargo, labels p.station⟩

variable {p : Parameter}

/-- A source arrival flag has no cargo index. Its value is uniquely
determined at the witness. The theorem below is uniform in the choice
of extension to inputs where the official cargo flags disagree. -/
abbrev Arrival (p : Parameter) := Input p → Fin p.od → Fin p.train → ℝ

def allEligible (p : Parameter) : Arrival p := fun d _ k =>
  if ∀ r, d.eligible k r = true then 1 else 0

def pull (arr : Arrival p) (d : Input p) : Data (axes p) where
  v0 := fun _ r => d.price ((tag p.cargo).symm r)
  v1 := fun y r => d.requested ((tag p.od).symm y) ((tag p.cargo).symm r)
  v2 := fun y _ s => if d.endpoint ((tag p.od).symm y) ((tag p.station).symm s) = true then 1 else 0
  v3 := fun y k => d.belongs ((tag p.od).symm y) ((tag p.train).symm k) = true
  v4 := fun y k => arr d ((tag p.od).symm y) ((tag p.train).symm k)
  v5 := fun s => d.stationCap ((tag p.station).symm s)
  v6 := fun k => d.trainCap ((tag p.train).symm k)
  v7 := fun _ s => d.handling ((tag p.station).symm s)
  v8 := fun k s => d.dwell ((tag p.train).symm k) ((tag p.station).symm s)
  v9 := d.handleTime
  v10 := d.handlingCost
  v11 := fun _ r => d.release ((tag p.cargo).symm r)
  v12 := fun _ r => d.deadline ((tag p.cargo).symm r)
  v13 := fun k => d.fixedStart ((tag p.train).symm k)
  v14 := fun k => d.fixedDuration ((tag p.train).symm k)
  v15 := fun k => d.distanceCost ((tag p.train).symm k)
  v16 := fun k => d.fixedLength ((tag p.train).symm k)
  v17 := fun _ => d.coachCap
  v18 := fun _ => d.coachCost
  v19 := fun k => d.dedicatedCost ((tag p.train).symm k)
  v20 := fun r => d.rejectCost ((tag p.cargo).symm r)
  v21 := d.waitCost
  v22 := fun s t => d.sectionLength ((tag p.station).symm s) ((tag p.station).symm t)
  v23 := fun s t => d.sectionTime ((tag p.station).symm s) ((tag p.station).symm t)
  v24 := fun s t => d.sectionCap ((tag p.station).symm s) ((tag p.station).symm t)
  v25 := d.bigM
  v26 := fun k => d.mode ((tag p.train).symm k) = 1
  v27 := fun k => d.mode ((tag p.train).symm k) = 2
  v28 := fun k => d.mode ((tag p.train).symm k) = 3
  v29 := fun s => d.role ((tag p.station).symm s) = 0
  v30 := fun s => d.role ((tag p.station).symm s) = 2
  v31 := fun s => d.role ((tag p.station).symm s) = 1

def project (d : Input p) (x : Decision (axes p)) : Plan p where
  quantity := fun y k r => x.v32 (tag p.od y) (tag p.train k) (tag p.cargo r)
  coaches := fun k => if d.mode k = 2 then (x.v33 (tag p.train k) : ℝ) else 0
  runs := fun k => if d.mode k = 3 then x.v34 (tag p.train k) else 0
  assigned := fun y k r => x.v35 (tag p.od y) (tag p.train k) (tag p.cargo r)
  departure := fun k => if d.mode k = 3 then x.v36 (tag p.train k) else 0
  visits := fun y k r s => if d.belongs y k = true ∧ d.mode k = 3 then
    x.v37 (tag p.train k) (tag p.od y) (tag p.cargo r) (tag p.station s) else 0
  arc := fun y k r s t => if d.belongs y k = true ∧ d.mode k = 3 then
    x.v38 (tag p.train k) (tag p.od y) (tag p.cargo r) (tag p.station s) (tag p.station t) else 0
  sequence := fun y k r s => if d.belongs y k = true ∧ d.mode k = 3 then
    (x.v39 (tag p.train k) (tag p.od y) (tag p.cargo r) (tag p.station s) : ℝ) else 0

def translated (arr : Arrival p) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun d => (realModel (axes p)).Raw (pull arr d)
  accepts := fun d => (realModel (axes p)).accepts (pull arr d)
  feasible := fun d => (realModel (axes p)).feasible (pull arr d)
  observe := fun d x => project d ((realModel (axes p)).observe (pull arr d) x)
  value := fun d x => (realModel (axes p)).value (pull arr d) x
  sense := (realModel (axes p)).sense

theorem typedInput (arr : Arrival p) (d : Input p) :
    (translated arr).accepts d ∧ defined (pull arr d) := by
  exact ⟨⟨True.intro, True.intro⟩, True.intro⟩

/-- Includes every nonoptimal lift with the exact objective expression,
    not only solutions satisfying the three separating constraints. -/
theorem projectedGraph (arr : Arrival p) (d : Input p) (z : Plan p) (v : ℝ) :
    PlanGraph.Reachable (translated arr) d z v ↔
      ∃ x : Decision (axes p), project d x = z ∧
        ModelJudge.Attains (sourceModel (axes p)) (pull arr d) x (some v) := by
  constructor
  · rintro ⟨x,hx,hobs,hv⟩
    exact ⟨x,hobs, (realGraph _ _ _).mp ⟨(typedInput arr d).1, x,hx,rfl,hv⟩⟩
  · rintro ⟨x,hobs,hatt⟩
    obtain ⟨_,y,hy,hxy,hv⟩ := (realGraph _ _ _).mpr hatt
    change y = x at hxy
    subst x
    exact ⟨y,hy,hobs,hv⟩

theorem transfer (arr : Arrival p) (d : Input p) (x : (translated arr).Raw d)
    (hx : (translated arr).feasible d x) :
    freightClauses353 d ((translated arr).observe d x) := by
  change feasible (pull arr d) x at hx
  have act := hx.2.1
  have svc := hx.2.2.2.2.2.2.2.1
  have hi := hx.2.2.2.2.2.2.2.2.2.2.1
  let z : Decision (axes p) := x
  refine ⟨fun k => z.v33 (tag p.train k),
          fun y k r => z.v35 (tag p.od y) (tag p.train k) (tag p.cargo r), ?_, ?_, ?_⟩
  · intro y k r
    exact act (tag p.od y) (tag p.train k) (tag p.cargo r)
  · intro k hk
    have hr : (pull arr d).v27 (tag p.train k) := by
      change d.mode ((tag p.train).symm (tag p.train k)) = 2
      simpa only [Equiv.symm_apply_apply, div_one] using hk
    have hs := svc (tag p.train k) hr
    refine le_trans ?_ hs
    apply le_of_eq
    refine Fintype.sum_equiv (tag p.od) _ _ ?_
    intro y
    exact (tag p.cargo).sum_comp (fun r => z.v35 (tag p.od y) (tag p.train k) r)
  · intro k
    exact hi (tag p.train k)

/-- At this input the single manuscript arrival indicator agrees with
    every cargo-specific flag. It does not collapse conflicting entries. -/
theorem arrivalsAgree (y : Fin freightSize353.od) (k : Fin freightSize353.train)
    (r : Fin freightSize353.cargo) :
    freightInput353.eligible k r = true ∧
    (pull (allEligible freightSize353) freightInput353).v4
      (tag freightSize353.od y) (tag freightSize353.train k) = 1 := by
  simp [pull, allEligible, freightInput353]

def idle : Decision (axes freightSize353) where
  v32 := fun _ _ _ => 0
  v33 := fun _ => 1
  v34 := fun _ => 0
  v35 := fun _ _ _ => 0
  v36 := fun _ => 0
  v37 := fun _ _ _ _ => 0
  v38 := fun _ _ _ _ _ => 0
  v39 := fun _ _ _ _ => 1

/-- The separation is not caused by an ill-typed or empty source instance. -/
theorem sourceWitness :
    ModelJudge.Attains (sourceModel (axes freightSize353))
      (pull (allEligible freightSize353) freightInput353) idle (some 0) := by
  apply (realGraph _ _ _).mp
  refine ⟨(typedInput _ _).1, idle, ?_, rfl, ?_⟩
  · change feasible _ idle
    unfold feasible
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
            ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals norm_num [row001,row002,row003,row004,row005,row006,row007,row008,row009,
      row010,row011,row012,row013,row014,row015,row016,row017,row018,row019,
      row020,row021,row022,row023,row024,row025,row026,row027,row028,row029,
      row030,row031,row032,row033,row034,row035,row036,pull,allEligible,freightInput353,idle]
    intro a ha
    by_cases hw : ((tag freightSize353.station).symm ⟨a,ha⟩).val = 0 <;> norm_num [hw]
  · change row000 _ idle = 0
    norm_num [row000, pull, allEligible, freightInput353, idle]

theorem arrivalIndependent (arr : Arrival freightSize353) :
    (model freightSize353).accepts freightInput353 ∧
    (translated arr).accepts freightInput353 ∧
    PlanGraph.Reachable (model freightSize353) freightInput353 freightPlan353 12 ∧
    ∀ v, ¬ PlanGraph.Reachable (translated arr) freightInput353 freightPlan353 v :=
  ⟨freightAccepted353, (typedInput _ _).1, verified.2.2.2.1,
   (verified.2.2.2.2 (translated arr) (transfer arr freightInput353)).1⟩

theorem allArrivals (arr : Arrival freightSize353) :
    ¬ PlanGraph.Strict.AllFeasible (model freightSize353) (translated arr) := by
  have hw := verified.2.2.2.2 (translated arr) (transfer arr freightInput353)
  exact PlanGraph.Strict.refuted_iff.mpr hw.2

end
end Rail353

theorem strictResult :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model freightSize353)
      (Rail353.translated (Rail353.allEligible freightSize353)) :=
  Rail353.allArrivals _

#print axioms Rail353.projectedGraph
#print axioms Rail353.transfer
#print axioms Rail353.sourceWitness
#print axioms Rail353.arrivalIndependent
#print axioms Rail353.arrivalsAgree
#print axioms strictResult
