namespace SelfOrder
open WholeReference IncompatibleTrains DedicatedRows PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

/- One OD with all three modes, positive demand, endpoint capacities
   and train capacities equal to the finite service bound. The one
   intermediate is used on the dedicated path. No hidden path is needed. -/
abbrev q1 : Parameter := ⟨1,3,1,3⟩
def data : Input q1 where
  mode := fun f => f.val + (1:ℝ)
  belongs := fun _ _ => true
  role := fun i => i.val
  endpoint := fun _ i => decide (i.val ≠ 1)
  price := fun _ => 10
  requested := fun _ _ => 1/2
  stationCap := fun _ => 1/2
  trainCap := fun _ => 1/2
  coachCap := 1/2
  sectionCap := fun _ _ => 1/2
  handling := fun _ => 1
  eligible := fun _ _ => true
  handlingCost := 1
  distanceCost := fun _ => 1
  coachCost := 1
  dedicatedCost := fun _ => 1
  rejectCost := fun _ => 1
  waitCost := 1
  fixedLength := fun _ => 1
  sectionLength := fun _ _ => 1
  release := fun _ => 0
  fixedStart := fun _ => 1
  dwell := fun _ _ => 1
  fixedDuration := fun _ => 1
  handleTime := 1
  sectionTime := fun _ _ => 1
  deadline := fun _ => 4
  bigM := 1/2

def shipped : Plan q1 where
  quantity := fun _ f _ => if f.val = 2 then 1/2 else 0
  coaches := fun f => if f.val = 1 then 1 else 0
  runs := fun f => if f.val = 2 then 1 else 0
  assigned := fun _ f _ => if f.val = 2 then 1 else 0
  visits := fun _ f _ i => if f.val = 2 ∧ i.val = 1 then 1 else 0
  arc := fun _ f _ i j => if f.val = 2 ∧ i.val+1 = j.val then 1 else 0
  departure := fun _ => 0
  sequence := fun _ f _ _ => if f.val = 2 then 1 else 0

theorem accepted : (profile q1).accepts data := by
  change (model q1).accepts data
  simp only [model,trainData,stationData,deadlineData,data,q1,Fin.forall_fin_succ,
    Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num

theorem active : (submitted q1).feasible data shipped := by
  dsimp only [submitted]
  norm_num [q1,data,shipped,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  all_goals try exact ⟨1, by norm_num⟩

theorem charged : (submitted q1).value data shipped = 1 ∧
    (profile q1).value data (shipped,shipped) = 1 := by
  dsimp only [submitted,profile,model,netProfit]
  simp only [q1,data,shipped,Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num

/-- The true activation bound already follows from nonnegative quantities
    and the demand row, even before selecting a service. -/
theorem bigMEnough (x : Plan q1) (hn : quantityDomain q1 data x)
    (hd : demandLimit q1 data x) (w : Fin q1.od) (f : Fin q1.train) (k : Fin q1.cargo) :
    x.quantity w f k ≤ data.bigM := by
  have t := hd w k
  have a := hn w 0 k
  have b := hn w 1 k
  have c := hn w 2 k
  simp only [q1,data,Fin.sum_univ_succ, Fin.sum_univ_zero] at t ⊢
  change x.quantity w 0 k + (x.quantity w 1 k + (x.quantity w 2 k + 0)) ≤ 1 / 2 at t
  have hf : f = 0 ∨ f = 1 ∨ f = 2 := by revert f; decide
  rcases hf with rfl|rfl|rfl <;> linarith only [t,a,b,c]

/-- The all-OD profile imposes the order inequality on the diagonal,
    while its arc mask sets the corresponding self arc to zero. -/
theorem necessary {p : Parameter} {d : Input p} {x : Plan p}
    (h : routeTests d x) (f : Fin p.train) (hf : d.mode f = 3)
    (w : Fin p.od) (k : Fin p.cargo) (i : Fin p.station) (hi : d.role i = 1) :
    1 ≤ d.bigM := by
  have z := h.2.2.2.2.2.2 w f k i i hf (by norm_num [arcDomain,hi])
  have t := h.2.2.2.1 w f k i i ⟨⟨rfl,by simpa using hf⟩,hi,hi⟩
  dsimp only at t
  rw [z] at t
  linarith

theorem empty (x : (profile q1).Raw data) :
    ¬ (profile q1).feasible data x := by
  intro hx
  have b := necessary hx.2 2 (by norm_num [q1,data]) 0 0 1 (by norm_num [q1,data])
  norm_num [data] at b

theorem separation :
    (profile q1).accepts data ∧
    Reachable (submitted q1) data shipped 1 ∧
    (∀ y v, ¬ Reachable (profile q1) data y v) ∧
    ¬ Equivalent (profile q1) (submitted q1) := by
  have none (y : Plan q1) (v : ℝ) : ¬ Reachable (profile q1) data y v := by
    rintro ⟨x,hx,_,_⟩
    exact empty x hx
  have pos : Reachable (submitted q1) data shipped 1 := ⟨shipped,active,rfl,charged.1⟩
  exact ⟨accepted,pos,none,fun h => none _ _ ((h.2 data accepted _ _).mpr pos)⟩
/-- Isolate the extra order requirement independently of the numeric
    witness. With the self arcs masked, it is exactly the additional
    threshold M ≥ 1 whenever a dedicated ordering row exists. -/
theorem diagonalSharp {p : Parameter} (d : Input p) (x : Plan p)
    (mask : ∀ w f k i, d.mode f = 3 → d.role i = 1 → x.arc w f k i i = 0) :
    stationOrder p d x ↔
      (∀ w f k i j, d.belongs w f = true → d.mode f = 3 → d.role i = 1 →
        d.role j = 1 → i ≠ j →
        x.sequence w f k i - d.bigM * (1 - x.arc w f k i j) + 1 ≤ x.sequence w f k j) ∧
      (∀ w f (_k : Fin p.cargo) i, d.belongs w f = true → d.mode f = 3 →
        d.role i = 1 → 1 ≤ d.bigM) := by
  constructor
  · intro h
    refine ⟨fun w f k i j hw hf hi hj _ =>
      h w f k i j ⟨⟨hw,by simpa using hf⟩,hi,hj⟩,?_⟩
    intro w f k i hw hf hi
    have t := h w f k i i ⟨⟨hw,by simpa using hf⟩,hi,hi⟩
    rw [mask w f k i hf hi] at t
    linarith only [t]
  · rintro ⟨diff,bound⟩ w f k i j ⟨⟨hw,hf⟩,hi,hj⟩
    rw [div_one] at hf
    by_cases e : i = j
    · subst j
      rw [mask w f k i hf hi]
      linarith only [bound w f k i hw hf hi]
    · exact diff w f k i j hw hf hi hj e

/-- In the separating shipment every distinct-station order condition
    is present, but the public same-station condition fails. -/
theorem onlyDiagonal : ¬ stationOrder q1 data shipped ∧
    (∀ w f k i j, data.belongs w f = true → data.mode f = 3 → data.role i = 1 →
      data.role j = 1 → i ≠ j →
      shipped.sequence w f k i - data.bigM * (1 - shipped.arc w f k i j) + 1 ≤
        shipped.sequence w f k j) := by
  constructor
  · intro h
    have t := h 0 2 0 1 1 (by norm_num [q1,data])
    norm_num [q1,data,shipped] at t
  · intro _ _ _ i j _ _ hi hj ne
    have e : i = j := Fin.ext (by
      change (i.val : ℝ) = 1 at hi
      change (j.val : ℝ) = 1 at hj
      exact_mod_cast hi.trans hj.symm)
    exact (ne e).elim

/-- Only the station-order relation is a parameter. Its two uses cover
    the public plan and the extended path on the full OD table. -/
def orderProfile (p : Parameter) (order : Input p → Plan p → Prop) :
    ModelJudge.Model (Input p) (Plan p) ℝ :=
  { profile p with feasible := fun d pair =>
      let x := pair.1
      let z := extend d x pair.2
      let scope := {d with belongs := fun _ _ => true}
      (demandLimit p d x ∧ selectedLoad p d x ∧ stationCapacity p d x ∧
       trainCapacity p d x ∧ handlingCapacity p d x ∧ fixedAvailability p d x ∧
       fixedDeadline p d x ∧ coachLink p d x ∧ coachLimit p d x ∧ coachLoad p d x ∧
       dedicatedUse p d x ∧ dedicatedAvailability p d x ∧ originFlow p d x ∧
       destinationFlow p d x ∧ incomingVisit p d x ∧ outgoingVisit p d x ∧
       order d x ∧ dedicatedDeadline p d x ∧ sectionLoad p d x ∧ quantityDomain p d x ∧
       coachDomain p d x ∧ assignmentDomain p d x ∧ routeDomains p d x ∧
       departureDomain p d x ∧ orderDomain p d x ∧ odEligibility p d x ∧
       timeEligibility p d x ∧ inactiveCoordinates p d x) ∧
      (sourceRows d z ∧ incomingVisit p scope z ∧ outgoingVisit p scope z ∧
       order scope z ∧ orderDomain p scope z ∧ routeDomains p scope z ∧
       ∀ w f k i j, d.mode f = 3 → ¬ arcDomain d i j → z.arc w f k i j = 0) }

theorem recover (p : Parameter) : orderProfile p (stationOrder p) = profile p := rfl

def distinctOrder {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  ∀ w f k i j, d.belongs w f = true → d.mode f = 3 → d.role i = 1 →
    d.role j = 1 → i ≠ j →
    x.sequence w f k i - d.bigM * (1 - x.arc w f k i j) + 1 ≤ x.sequence w f k j

/-- Same inputs, same actual shipment and same auxiliary plan as before.
    Both the reference rows and the full train/OD path rows are checked. -/
theorem restored :
    (orderProfile q1 distinctOrder).feasible data (shipped,shipped) := by
  dsimp only [orderProfile]
  simp only [demandLimit,selectedLoad,stationCapacity,trainCapacity,handlingCapacity,
    fixedAvailability,fixedDeadline,coachLink,coachLimit,coachLoad,dedicatedUse,
    dedicatedAvailability,originFlow,destinationFlow,incomingVisit,outgoingVisit,
    distinctOrder,dedicatedDeadline,sectionLoad,quantityDomain,coachDomain,assignmentDomain,
    routeDomains,departureDomain,orderDomain,odEligibility,timeEligibility,inactiveCoordinates,
    sourceRows,extend,arcDomain]
  norm_num [q1,data,shipped,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  all_goals try exact ⟨1,by norm_num⟩

theorem restoredGraph :
    ModelJudge.Attains (orderProfile q1 distinctOrder) data shipped 1 ∧
    ModelJudge.Attains (submitted q1) data shipped 1 ∧
    ¬ ModelJudge.Attains (profile q1) data shipped 1 := by
  refine ⟨⟨accepted,(shipped,shipped),restored,rfl,charged.2⟩,
    ⟨True.intro,shipped,active,rfl,charged.1⟩,?_⟩
  rintro ⟨_,x,hx,_,_⟩
  exact empty x hx

def rowThreshold {p : Parameter} (d : Input p) : Prop :=
  ∀ (_w : Fin p.od) f (_k : Fin p.cargo) i,
    d.mode f = 3 → d.role i = 1 → 1 ≤ d.bigM

/-- The all-OD order check already covers every compatible public row. -/
theorem orderVisible {p : Parameter} (d : Input p) (x y : Plan p)
    (h : stationOrder p {d with belongs := fun _ _ => true} (extend d x y)) :
    stationOrder p d x := by
  rintro w f k i j ⟨⟨hw,hf⟩,hi,hj⟩
  have t := h w f k i j ⟨⟨rfl,hf⟩,hi,hj⟩
  simpa only [extend,hw,if_true] using t

/-- On arbitrary data, the two *complete* graphs differ only by a
    data-only threshold. No reconstruction of private routes is needed. -/
theorem rowIff {p : Parameter} (d : Input p) (x y : Plan p) :
    (profile p).feasible d (x,y) ↔
      (orderProfile p distinctOrder).feasible d (x,y) ∧ rowThreshold d := by
  constructor
  · intro h
    have bound : rowThreshold d := fun w f k i hf hi => necessary h.2 f hf w k i hi
    have drop (u : Input p) (z : Plan p) (ho : stationOrder p u z) :
        distinctOrder u z :=
      fun w f k i j hw hf hi hj _ => ho w f k i j ⟨⟨hw,by simpa using hf⟩,hi,hj⟩
    rcases h with ⟨⟨a,b,c,e,g,j,l,m,n,o,r,s,t,u,v,w,ord,z⟩,aa,ab,ac,alt,rest⟩
    exact ⟨⟨⟨a,b,c,e,g,j,l,m,n,o,r,s,t,u,v,w,drop _ _ ord,z⟩,
      aa,ab,ac,drop _ _ alt,rest⟩,bound⟩
  · rintro ⟨⟨⟨a,b,c,e,g,j,l,m,n,o,r,s,t,u,v,w,_,z⟩,aa,ab,ac,alt,ad,ae,mask⟩,bound⟩
    have whole : stationOrder p {d with belongs := fun _ _ => true} (extend d x y) := by
      apply (diagonalSharp _ _ (by
        intro w f k i hf hi
        change d.role i = 1 at hi
        exact mask w f k i i hf (by norm_num [arcDomain,hi]))).mpr
      exact ⟨alt,fun w f k i _ hf hi => bound w f k i hf hi⟩
    exact ⟨⟨a,b,c,e,g,j,l,m,n,o,r,s,t,u,v,w,orderVisible d x y whole,z⟩,
      aa,ab,ac,whole,ad,ae,mask⟩

theorem completeIff {p : Parameter} (d : Input p) (plan : Plan p) (v : ℝ) :
    ModelJudge.Attains (profile p) d plan v ↔
      ModelJudge.Attains (orderProfile p distinctOrder) d plan v ∧ rowThreshold d := by
  constructor
  · rintro ⟨hd,⟨x,y⟩,hx,hp,hv⟩
    obtain ⟨ok,th⟩ := (rowIff d x y).mp hx
    exact ⟨⟨hd,(x,y),ok,hp,hv⟩,th⟩
  · rintro ⟨⟨hd,⟨x,y⟩,hx,hp,hv⟩,th⟩
    exact ⟨hd,(x,y),(rowIff d x y).mpr ⟨hx,th⟩,hp,hv⟩

end
end SelfOrder
#print axioms SelfOrder.accepted
#print axioms SelfOrder.active
#print axioms SelfOrder.charged
#print axioms SelfOrder.bigMEnough
#print axioms SelfOrder.necessary
#print axioms SelfOrder.empty
#print axioms SelfOrder.separation
#print axioms SelfOrder.diagonalSharp
#print axioms SelfOrder.onlyDiagonal
#print axioms SelfOrder.recover
#print axioms SelfOrder.restored
#print axioms SelfOrder.restoredGraph
#print axioms SelfOrder.orderVisible
#print axioms SelfOrder.rowIff
#print axioms SelfOrder.completeIff
