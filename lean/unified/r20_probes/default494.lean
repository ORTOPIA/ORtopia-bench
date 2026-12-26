namespace Live494
open WholeReference Reload Classical
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
variable {p : Parameter} (d : Input p)
abbrev Row := Place × ℝ
abbrev Index (L : Stops) := Fin L.length
def padded (r : Route) : Stops := (none,0)::(r.visits ++ [(none,r.finish)])
def service (a : Row) := a.1.elim 0 d.service
def quantity (a : Row) := a.1.elim 0 d.quantity
def centres' (a : Allocation p) := ∀ j,
  (∑ i, if a i = a j then (d.home i).1-(a j).1 else 0) = 0 ∧
  (∑ i, if a i = a j then (d.home i).2-(a j).2 else 0) = 0 ∧
  (∀ i, squared (d.home j) (a j) ≤ squared (d.home j) (a i)) ∧
  Real.sqrt (squared (d.home j) (a j)) ≤ d.radius j ∧ d.radius j ≤ d.siteRadius (a j)
def rows (a : Allocation p) (L : Stops) : Prop :=
  ∀ i : Index L, (L.get i).2 ≥ 0 ∧
    ((L.get i).1 ≠ none → ∃ j, (L.get i).1 = some (a j))
def countAt (c : Point) (L : Stops) : ℝ :=
  ∑ i : Index L, if (L.get i).1 = some c then (1:ℝ) else 0
def times (L : Stops) : Prop :=
  ∀ i j : Index L, j.val = i.val + 1 →
    (L.get j).2 ≥ (L.get i).2 + service d (L.get i) + d.distance (L.get i).1 (L.get j).1 / d.speed
def legsOK (L : Stops) : Prop :=
  ∀ i j : Index L,
    (i.val < j.val ∧ (L.get i).1 = none ∧ (L.get j).1 = none ∧
      ∀ k : Index L, i.val < k.val ∧ k.val < j.val → (L.get k).1 ≠ none) →
    j.val ≥ i.val+2 ∧
      (∑ k : Index L, if i.val < k.val ∧ k.val < j.val then quantity d (L.get k) else 0) ≤ d.capacity

def routeTest (x : Plan p) :=
  centres' d x.locations ∧
  (∀ a, centres' d a → (sites x.locations).card ≤ (sites a).card ∧
      ((sites x.locations).card = (sites a).card → scatter d x.locations ≤ scatter d a)) ∧
  (∑ k, if x.routes k ≠ none then (1:ℝ) else 0) ≤ d.fleet ∧
  (∀ k r, x.routes k = some r → (r.visits.length + 1 ≥ 2 ∧
    r.visits.length + 1 ≤ 2*(sites x.locations).card) ∧ rows x.locations (padded r)) ∧
  (∀ j, (∑ k, (x.routes k).elim 0 fun r => countAt (x.locations j) (padded r)) = 1) ∧
  (∀ k r, x.routes k = some r → legsOK d (padded r)) ∧
  ∀ k r, x.routes k = some r → times d (padded r)

theorem asSubmitted (x : Plan p) : (submitted p).feasible d x ↔ routeTest d x := by
  simp only [submitted,routeTest,centres',squared,scatter,pow_two,legsOK,times,padded,
    countAt,service,quantity,rows,sites]
  all_goals
    constructor
    · rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩
      refine ⟨h1,h2,h3,h4,h5,?_,?_⟩
      · intro k r hk i j h; exact h6 k r i j ⟨hk,h⟩
      · intro k r hk i j h; exact h7 k r i j ⟨hk,h⟩
    · rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩
      refine ⟨h1,h2,h3,h4,h5,?_,?_⟩
      · intro k r i j h; exact h6 k r h.1 i j h.2
      · intro k r i j h; exact h7 k r h.1 i j h.2

theorem asCentres (a : Allocation p) : centres' d a ↔ centres d a := by
  unfold centres' centres radius
  apply forall_congr'
  intro j; tauto

variable (L : Stops) (z : Row)
theorem shift (i : Index L) : (z::L).get i.succ = L.get i := rfl
theorem zero : (z::L).get (0 : Fin (L.length+1)) = z := rfl
theorem allCons (q : Index (z::L) → Prop) :
    (∀ i, q i) ↔ q (0 : Fin (L.length+1)) ∧ ∀ i : Index L, q i.succ :=
  Fin.forall_fin_succ
theorem sumCons (q : Index (z::L) → ℝ) :
    (∑ i, q i) = q (0 : Fin (L.length+1)) + ∑ i : Index L, q i.succ :=
  Fin.sum_univ_succ q

def untilDepot (load : ℝ) (visited : Bool) (L : Stops) : Prop :=
  ∀ j : Index L, (L.get j).1 = none →
    (∀ k : Index L, k.val < j.val → (L.get k).1 ≠ none) →
    (visited = true ∨ 0 < j.val) ∧
    load + (∑ k : Index L, if k.val < j.val then quantity d (L.get k) else 0) ≤ d.capacity

theorem afterHead :
    legsOK d (z::L) ↔ legsOK d L ∧ (z.1 = none → untilDepot d 0 false L) := by
  constructor
  · intro h
    constructor
    · intro i j hh
      have e := h i.succ j.succ
      simp only [shift, Fin.val_succ,Nat.succ_lt_succ_iff, allCons,Fin.val_zero,
          Nat.not_lt_zero,false_and, false_implies,true_and, sumCons,
          if_false, zero_add, ge_iff_le] at e
      exact ⟨by have := (e hh).1;omega,(e hh).2⟩
    · intro hz j hj hk
      have e := h (0 : Fin (L.length+1)) j.succ
      simp only [shift, zero, Fin.val_succ,Fin.val_zero, Nat.zero_lt_succ, allCons,
         Nat.not_lt_zero,false_and,false_implies,true_and,sumCons, if_false, zero_add,
         Nat.succ_lt_succ_iff,hz,hj,ge_iff_le] at e
      exact ⟨Or.inr (by have := (e hk).1; omega), by simpa using (e hk).2⟩
  · rintro ⟨h,hd⟩ i j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        simp only [shift,zero,Fin.val_succ,Fin.val_zero,Nat.zero_lt_succ,allCons,
          Nat.not_lt_zero,false_and,false_implies,true_and,sumCons, if_false,
          zero_add,Nat.succ_lt_succ_iff,ge_iff_le]
        rintro ⟨hz,hj,hk⟩
        obtain ⟨he,hw⟩ := hd hz j hj hk
        simp only [zero_add, Bool.false_eq_true, false_or] at he hw
        exact ⟨by omega, hw⟩
      | succ i =>
        simp only [shift,Fin.val_succ,Nat.succ_lt_succ_iff,allCons,Fin.val_zero,
          Nat.not_lt_zero,false_and,false_implies,true_and,sumCons,
          if_false,zero_add,ge_iff_le]
        intro hh
        exact ⟨by have := (h i j hh).1; omega,(h i j hh).2⟩

theorem depotFirst (t b : ℝ) (v : Bool) :
    untilDepot d b v ((none,t)::L) ↔ v = true ∧ b ≤ d.capacity := by
  simp only [untilDepot,allCons,shift,zero, Fin.val_succ,Fin.val_zero,Nat.zero_lt_succ,
    Nat.not_lt_zero,false_implies,true_and,sumCons,if_false,Finset.sum_const_zero,
    add_zero,or_false,forall_true_left, and_true, not_true_eq_false, false_and]
  simp

theorem siteFirst (c : Point) (t b : ℝ) (v : Bool) :
    untilDepot d b v ((some c,t)::L) ↔ untilDepot d (b+d.quantity c) true L := by
  simp only [untilDepot,allCons,shift,zero, Fin.val_succ,Fin.val_zero,Nat.zero_lt_succ,
    Nat.not_lt_zero,false_implies,true_and,sumCons,if_false,if_true,Finset.sum_const_zero,
    add_zero,or_false,forall_true_left, and_true, ne_eq, Option.some_ne_none,not_false_eq_true,
    or_true,true_or,Nat.succ_lt_succ_iff,add_assoc,quantity,Option.elim]

theorem timesHead (a b : Row) :
    times d (a::b::L) ↔
    a.2 + service d a + d.distance a.1 b.1 / d.speed ≤ b.2 ∧ times d (b::L) := by
  constructor
  · intro h
    refine ⟨h (0 : Fin ((b::L).length+1)) (0 : Fin (L.length+1)).succ rfl,?_⟩
    intro i j hij
    exact h i.succ j.succ (by simp only [Fin.val_succ,hij])
  · rintro ⟨ha,ht⟩ i j hij
    cases j using Fin.cases with
    | zero => simp at hij
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        have he : j = (0 : Fin (L.length+1)) := Fin.ext (by simp at hij; exact hij)
        subst j;exact ha
      | succ i => exact ht i j (by simp only [Fin.val_succ,Nat.succ.injEq] at hij;omega)

theorem tailTimes (a : Row) (f : ℝ) :
    times d (a::[(none,f)]) ↔ a.2 + service d a + d.distance a.1 none / d.speed ≤ f := by
  rw [timesHead]
  simp [times,Index]

theorem noLegs (a : Row) : legsOK d [a] := by
  simp [legsOK,Index]

theorem rowsSite (a : Allocation p) (t : ℝ) (c : Point) :
    rows a ((some c,t)::L) ↔ 0 ≤ t ∧ c ∈ sites a ∧ rows a L := by
  simp only [rows,allCons,zero,shift,Option.some_ne_none,not_false_eq_true,forall_true_left,
    Option.some.injEq,member,ge_iff_le, and_assoc]
  simp [eq_comm]
theorem rowsDepot (a : Allocation p) (t : ℝ) :
    rows a ((none,t)::L) ↔ 0 ≤ t ∧ rows a L := by
  simp only [rows,allCons,zero,shift,ne_eq,not_true_eq_false,false_implies,and_true,ge_iff_le]

theorem journeyRows (a : Allocation p) (f : ℝ) (v : Row) (b : ℝ) :
    journey d (sites a) f v.1 (v.2+service d v) b L ↔
      rows a (L++[(none,f)]) ∧ times d (v::(L++[(none,f)])) ∧
      legsOK d (L++[(none,f)]) ∧ untilDepot d b v.1.isSome (L++[(none,f)]) := by
  induction L generalizing v b with
  | nil =>
    rw [List.nil_append, journey, tailTimes, rowsDepot, depotFirst]
    have h : rows a [] := by simp [rows,Index]
    simp only [h,noLegs,true_and,and_true]
    tauto
  | cons z L ih =>
    rcases z with ⟨_|c,t⟩
    · rw [List.cons_append,journey,rowsDepot,timesHead,afterHead,depotFirst]
      have ih' := ih (none,t) 0
      simp only [service,Option.elim,add_zero] at ih'
      simp only [ih', forall_true_left]
      tauto
    · rw [List.cons_append,journey,rowsSite,timesHead,afterHead,siteFirst]
      have ih' := ih (some c,t) (b+d.quantity c)
      simp only [service,Option.elim,Option.isSome] at ih'
      simp only [ih',Option.some_ne_none,false_implies,and_true]
      tauto

theorem journeyFull (a : Allocation p) (r : Route) :
    journey d (sites a) r.finish none 0 0 r.visits ↔
      rows a (padded r) ∧ legsOK d (padded r) ∧ times d (padded r) := by
  have h := journeyRows d r.visits a r.finish (none,0) 0
  simp only [service,Option.elim,add_zero,Option.isSome] at h
  unfold padded
  rw [rowsDepot,afterHead,h]
  simp only [le_refl,forall_true_left,true_and]
  tauto

theorem counted (c : Point) :
    countAt c L = ↑(Reload.count c L) := by
  induction L with
  | nil => simp [countAt,Index,Reload.count]
  | cons z L ih =>
    unfold countAt at ih ⊢
    rw [sumCons,zero]
    simp only [shift,ih,Reload.count,List.filter]
    by_cases h : z.1 = some c <;> simp [h,add_comm]

theorem countOnce (c : Point) (o : Option Route) :
    (o.elim 0 fun r => countAt c (padded r)) = (visitCount c o : ℝ) := by
  cases o with
  | none => simp [Option.elim,visitCount]
  | some r => simp [Option.elim, counted,padded,Reload.count,visitCount,List.filter_append]

theorem fleetOnce (o : Option Route) :
    (if o ≠ none then (1:ℝ) else 0) = (Nat.cast (if o.isSome then (1:ℕ) else 0):ℝ) := by
  cases o <;> simp

theorem exactFeas (x : Plan p) (hd : (model p).accepts d) :
    (submitted p).feasible d x ↔ (model p).feasible d x := by
  rw [asSubmitted]
  change routeTest d x ↔ (gold p).feasible d x
  rw [← itineraryEq hd]
  have fuel : ((∑ k, if x.routes k ≠ none then (1:ℝ) else 0) ≤ d.fleet) ↔
      (∑ k, if (x.routes k).isSome then (1:ℕ) else 0) ≤ d.fleet := by
    rw [← Nat.cast_le (α:=ℝ), Nat.cast_sum]
    have eq : (∑ k, if x.routes k ≠ none then (1:ℝ) else 0) =
        ∑ k, (Nat.cast (if (x.routes k).isSome then 1 else 0):ℝ) :=
      Finset.sum_congr rfl (fun i _ => fleetOnce (x.routes i))
    rw [eq]
  simp only [routeTest,asCentres, fuel,← Nat.cast_sum, Nat.cast_le, countOnce,
    Nat.cast_eq_one, itinerary,best,journeyFull]
  constructor
  · rintro ⟨ha,hb,hf,hl,hc,hs,ht⟩
    refine ⟨⟨ha,hb⟩,hf,fun k r hk => ⟨(hl k r hk).1,(hl k r hk).2,hs k r hk,ht k r hk⟩,?_⟩
    intro c h
    obtain ⟨j,rfl⟩ := (member _ _).mp h
    exact hc j
  · rintro ⟨⟨ha,hb⟩,hf,hr,hc⟩
    exact ⟨ha,hb,hf,fun k r hk => ⟨(hr k r hk).1,(hr k r hk).2.1⟩,
      fun j => hc _ ((member _ _).mpr ⟨j,rfl⟩),
      fun k r hk => (hr k r hk).2.2.1,fun k r hk => (hr k r hk).2.2.2⟩

def fare (a b : Row) := d.distance a.1 b.1 * d.rate a.1 b.1
def penalty (a : Row) := a.1.elim 0 fun c =>
  max ((d.park c).1-a.2) 0 + max (a.2-(d.park c).2) 0
def drive (l : Stops) :=
  ∑ i : Index l, ∑ j : Index l, if j.val=i.val+1 then fare d (l.get i) (l.get j) else 0
def fine (l : Stops) := ∑ i : Index l, penalty d (l.get i)

theorem driveStep (a b : Row) :
    drive d (a::b::L) = fare d a b + drive d (b::L) := by
  unfold drive
  rw [sumCons]
  congr 1
  · rw [sumCons]
    simp only [Fin.val_zero,Fin.val_succ,zero_add,zero_ne_one,if_false,Nat.succ.injEq,zero,shift]
    rw [sumCons]
    simp only [zero,shift, Fin.val_zero,Fin.val_succ,if_true,Nat.succ_ne_zero,if_false,
       Finset.sum_const_zero,add_zero]
  · apply Finset.sum_congr rfl
    intro i _
    rw [sumCons]
    simp only [zero,shift, Fin.val_zero,Fin.val_succ, show ∀ n : ℕ, 0 ≠ n+1 from fun n => by omega,if_false,
       zero_add,Nat.succ.injEq]

theorem driveEq (a : Row) (f : ℝ) :
    drive d (a::(L++[(none,f)])) = travel d a.1 L := by
  induction L generalizing a with
  | nil => simp [driveStep,travel,fare,show drive d [(none,f)] = 0 by simp [drive,Index]]
  | cons z L ih =>
    rcases z with ⟨b,t⟩
    rw [List.cons_append,driveStep,ih,travel]
    rfl

theorem fineStep (a : Row) : fine d (a::L) = penalty d a + fine d L := by
  unfold fine
  rw [sumCons]
  rfl

theorem fineEq (f : ℝ) : fine d (L++[(none,f)]) = deviation d L := by
  induction L with
  | nil => simp [fine,Index,penalty,Option.elim,deviation]
  | cons z L ih =>
    rcases z with ⟨_|b,t⟩ <;> simp [fineStep,ih,penalty,Option.elim,deviation]

theorem exactValue (x : Plan p) : (submitted p).value d x = (model p).value d x := by
  change (∑ k, (d.weights 0 * d.fixedCost k * (if x.routes k ≠ none then (1:ℝ) else 0) +
    (x.routes k).elim 0 (fun r => d.weights 1 * drive d (padded r) +
       d.weights 2 * fine d (padded r)))) = _
  apply Finset.sum_congr rfl
  intro k _
  cases h : x.routes k with
  | none => simp [Option.elim]
  | some r => simp [Option.elim,padded,driveEq,fineStep,fineEq,penalty,add_assoc]

theorem checked (p : Parameter) : PlanGraph.Equivalent (model p) (submitted p) := by
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd x hx
    exact ⟨x,(exactFeas d x hd).mpr hx,rfl,exactValue d x⟩
  · intro d hd x hx
    exact ⟨x,(exactFeas d x hd).mp hx,rfl,(exactValue d x).symm⟩
#print axioms checked
end
end Live494
