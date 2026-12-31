namespace LockerCompletion
open WholeReference LockerDomains FlightConditions PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {p : Parameter}

def emptyPlan (n : Nat) : Plan q := fun i j => if i = j then n else 0

def flightData (n : Nat) : (submitted q).Raw (route 1 0 1) :=
  ⟨emptyPlan n,{0},fun _ => 0,fun _ => 1,fun _ => 0,fun _ _ => false,fun _ _ => true⟩

theorem oneFlight (n : Nat) : (submitted q).feasible (route 1 0 1) (flightData n) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [flightData,route,q,Fin.forall_fin_succ]
  · simp only [flightData,Finset.sum_singleton]
    norm_num [emptyPlan,route,q,Fin.forall_fin_succ]
  · norm_num [flightData,emptyPlan,route,q,Fin.forall_fin_succ,Fin.sum_univ_succ]
  · rintro W ⟨_,_,hz,⟨h,a|a⟩,cl⟩
    · have := hz _ a
      norm_num [route] at this
    · have := hz _ ((cl h).mpr a)
      norm_num [route] at this
  · norm_num [flightData]
  · norm_num [flightData,route]
  · norm_num [flightData]
  · norm_num [flightData,route,q,Fin.sum_univ_succ]
  · norm_num [flightData]
  · norm_num [flightData,route]
  · simp only [flightData,Finset.sum_singleton]
    intro i t _
    fin_cases i <;> norm_num [flightData,route,q] <;> split_ifs <;> norm_num

theorem separation (a : Assumptions) :
    (profile q a).accepts (route 1 0 1) ∧
    Reachable (submitted q) (route 1 0 1) (emptyPlan 1) 0 ∧
    (∀ v, ¬ Reachable (profile q a) (route 1 0 1) (emptyPlan 1) v) ∧
    ¬ Equivalent (profile q a) (submitted q) := by
  have ok : (profile q a).accepts (route 1 0 1) := by
    refine ⟨admitted _ _ _ zero_le_one,fun _ _ => (by decide : (0:Fin 2) ≠ 1),
      fun _ _ => le_rfl,?_⟩
    intro _ i j e
    simp [route,e]
  have yes : Reachable (submitted q) (route 1 0 1) (emptyPlan 1) 0 := by
    refine ⟨flightData 1,oneFlight 1,rfl,?_⟩
    dsimp only [submitted]
    norm_num [q,route,flightData,emptyPlan,Fin.sum_univ_succ]
  have no (v : ℝ) : ¬ Reachable (profile q a) (route 1 0 1) (emptyPlan 1) v := by
    rintro ⟨y,hy,eq,_⟩
    change y.empty = emptyPlan 1 at eq
    have h : y.empty 0 0 = 0 := (hy.1 0).1
    rw [eq] at h
    simp [emptyPlan] at h
  exact ⟨ok,yes,no,fun h => no _ ((h.2 _ ok _ _).mpr yes)⟩

/-- The handwritten variables have domain i ≠ j (draft line 18). This is
    an observation map only. It neither restricts nor amends any flight. -/
def visible (x : Plan p) : Plan p := fun i j => if i = j then 0 else x i j

def exposed (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  { submitted p with observe := fun _ x => visible x.1 }

/-- For any full witness, including its flight links, one may freely fill
    every unused diagonal entry. All constraints and the cost are preserved. -/
theorem repack {d : Input p} (x : (submitted p).Raw d) (z : Plan p)
    (hz : ∀ i j, i ≠ j → x.1 i j = z i j) :
    ((submitted p).feasible d x → (submitted p).feasible d (z,x.2)) ∧
    (submitted p).value d x = (submitted p).value d (z,x.2) := by
  constructor
  · rintro ⟨loaded,⟨ne,hcnt⟩,stocks,cuts,nonneg,rel,time,indeg,outdeg,orig,park⟩
    refine ⟨loaded,⟨ne,fun i j ij => (hcnt i j ij).trans (hz i j ij)⟩,?_,?_,
      nonneg,rel,time,indeg,outdeg,orig,park⟩
    · intro i
      have out : (∑ j, if j ≠ i then (x.1 i j : Int) else 0) =
          ∑ j, if j ≠ i then (z i j : Int) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases e : j = i
        · simp [e]
        · simp [e,hz i j (Ne.symm e)]
      have inn : (∑ j, if j ≠ i then (x.1 j i : Int) else 0) =
          ∑ j, if j ≠ i then (z j i : Int) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases e : j = i
        · simp [e]
        · simp [e,hz j i e]
      dsimp only
      rw [←out,←inn]
      exact stocks i
    · intro S ht
      have eq : (∑ i in S, ∑ j, if j ∉ S then x.1 i j + x.1 j i else 0) =
          ∑ i in S, ∑ j, if j ∉ S then z i j + z j i else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ S
        · simp [hj]
        · have e : i ≠ j := by rintro rfl; exact hj hi
          simp [hj,hz i j e,hz j i (Ne.symm e)]
      dsimp only
      rw [←eq]
      exact cuts S ht
  · dsimp only [submitted]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : i = j
    · simp [e]
    · simp [e,hz i j e]

theorem graphProjection (d : Input p) (y : Plan p) (v : ℝ) :
    Reachable (exposed p) d y v ↔
      (∀ i, y i i = 0) ∧ Reachable (submitted p) d y v := by
  constructor
  · rintro ⟨x,hx,he,hv⟩
    change visible x.1 = y at he
    subst y
    have eq := repack (d := d) x (visible x.1) (by intro i j e; simp [visible,e])
    exact ⟨by intro i; simp [visible],(visible x.1,x.2),eq.1 hx,rfl,eq.2.symm.trans hv⟩
  · rintro ⟨diag,x,hx,he,hv⟩
    refine ⟨x,hx,?_,hv⟩
    change x.1 = y at he
    change visible x.1 = y
    rw [he]
    funext i j
    by_cases e : i = j <;> simp [visible,e,diag]

/-- The same loaded flight witnesses zero cost on both sides after
    removing padding, including the original nonzero padding witness. -/
theorem commonFlight (a : Assumptions) :
    Reachable (exposed q) (route 1 0 1) (emptyPlan 0) 0 ∧
    Reachable (profile q a) (route 1 0 1) (emptyPlan 0) 0 := by
  constructor
  · refine ⟨flightData 1,oneFlight 1,?_,?_⟩
    · change visible (emptyPlan 1) = emptyPlan 0
      funext i j
      by_cases e : i = j <;> simp [visible,emptyPlan,e]
    · dsimp only [exposed,submitted]
      norm_num [q,route,flightData,emptyPlan,Fin.sum_univ_succ]
  · refine ⟨run 1,feasibleRun _ _ _ le_rfl,?_,?_⟩
    · change (run 1).empty = emptyPlan 0
      funext i j
      simp [run,emptyPlan]
    · dsimp only [profile,model]
      simp [run]

theorem mustDiffer {d : Input p} {y : Plan p} {v : ℝ}
    (h : Reachable (exposed p) d y v) (k : Task p) : d.origin k ≠ d.destination k := by
  rcases h with ⟨x,hx,_,_⟩
  obtain ⟨mem,a,b⟩ := hx.1 k
  exact fun eq => hx.2.1.1 _ mem (a.trans (eq.trans b.symm))

/-- A genuine difference for any public input policy that permits
    same-site jobs. No dormant coordinate or flight choice can repair it. -/
theorem publicDifference (a : Assumptions) (ha : a.differentSites = false) :
    (profile q a).accepts (route 0 0 1) ∧
    Reachable (profile q a) (route 0 0 1) (emptyPlan 0) 0 ∧
    (∀ y v, ¬ Reachable (exposed q) (route 0 0 1) y v) ∧
    ¬ Equivalent (profile q a) (exposed q) := by
  have ok := (isolate a).1.mpr ha
  have yes : Reachable (profile q a) (route 0 0 1) (emptyPlan 0) 0 := by
    refine ⟨run 0,sourceDifference.2.1,?_,?_⟩
    · change (run 0).empty = emptyPlan 0
      funext i j
      simp [run,emptyPlan]
    · dsimp only [profile,model]
      simp [run]
  have no (y : Plan q) (v : ℝ) : ¬ Reachable (exposed q) (route 0 0 1) y v :=
    fun h => mustDiffer h 0 rfl
  exact ⟨ok,yes,no,fun h => no _ _ ((h.2 _ ok _ _).mp yes)⟩

/-- Dropping the source's positive-distance assumption is consequential:
    two real jobs can form a zero-time cycle without any initial drone.
    In particular this is not explained by empty-leg padding. -/
abbrev z : Parameter := ⟨2,2,0⟩
def loop : Input z where
  origin := id
  destination := fun k => if k = 0 then 1 else 0
  release := fun _ => 0
  home := Fin.elim0
  initial := fun _ => 0
  capacity := fun _ => 1
  distance := fun _ _ => 0
  loadTime := 0
  speed := 1

def loopWitness : (submitted z).Raw loop :=
  ⟨fun _ _ => 0,{0,1},fun f => if f = 0 then 0 else 1,
   fun f => if f = 0 then 1 else 0,fun _ => 0,fun _ _ => true,Fin.elim0⟩

theorem loopOk : (submitted z).feasible loop loopWitness := by
  dsimp only [submitted,loopWitness]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [loop,z,Fin.forall_fin_succ]
  · simp only [Finset.sum_insert (show (0:Nat) ∉ ({1}:Finset Nat) by decide),Finset.sum_singleton]
    norm_num [loop,z,Fin.forall_fin_succ]
  · simp only [loop,z,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
    norm_num
  · rintro W ⟨_,ne,_,⟨k,h⟩,stable⟩
    have mem : loop.origin k ∈ W := h.elim id (stable k).mpr
    have stable0 := stable 0
    norm_num [loop,z] at stable0 mem
    apply (ne (Finset.eq_univ_of_forall (by
      norm_num [z,Fin.forall_fin_succ]
      fin_cases k <;> simp at mem <;> tauto))).elim
  · norm_num
  · norm_num [loop]
  · norm_num [loop,z]
  · simp only [Finset.sum_insert (show (0:Nat) ∉ ({1}:Finset Nat) by decide),Finset.sum_singleton]
    norm_num [loop,z]
  · simp only [Finset.sum_insert (show (0:Nat) ∉ ({1}:Finset Nat) by decide),Finset.sum_singleton]
    norm_num [loop,z]
  · exact fun k => Fin.elim0 k
  · simp only [Finset.sum_insert (show (0:Nat) ∉ ({1}:Finset Nat) by decide),Finset.sum_singleton]
    norm_num [loop,z,Fin.forall_fin_succ]

theorem requiresDistance (a : Assumptions) (ha : a.positiveDistances = false) :
    (profile z a).accepts loop ∧ ¬ (profile z manuscript).accepts loop ∧
    Reachable (exposed z) loop (fun _ _ => 0) 0 ∧
    (∀ y v, ¬ Reachable (profile z a) loop y v) ∧
    ¬ Equivalent (profile z a) (exposed z) := by
  have ok : (profile z a).accepts loop := by
    refine ⟨?_,fun _ => ?_,fun _ _ => le_rfl,fun bad => by simp [ha] at bad⟩
    · norm_num [model,loop,z,Drone,Fin.sum_univ_zero]
    · norm_num [WholeReference.Task,loop,z,Fin.forall_fin_succ]
  have bad : ¬ (profile z manuscript).accepts loop :=
    fun h => (lt_irrefl (0:ℝ)) (h.2.2.2 rfl 0 1 (by decide))
  have yes : Reachable (exposed z) loop (fun _ _ => 0) 0 := by
    refine ⟨loopWitness,loopOk,?_,?_⟩
    · change visible (p := z) (fun _ _ => 0) = _
      funext i j
      simp [visible]
    · dsimp only [exposed,submitted]
      simp [loop]
  have no (y : Plan z) (v : ℝ) : ¬ Reachable (profile z a) loop y v := by
    rintro ⟨x,hx,_,_⟩
    have e := hx.2.2.2.1 0
    norm_num [countFlights,Drone,z,Fin.sum_univ_zero] at e
  exact ⟨ok,bad,yes,no,fun h => no _ _ ((h.2 _ ok _ _).mpr yes)⟩

/-- Even after projecting away the diagonal, the frozen total function
    Nat → Fin p.sites has no value on the accepted empty-site input. This
    is a representation issue unrelated to flight scheduling. -/
theorem emptyDomain (a : Assumptions) :
    ¬ ∀ p, Equivalent (profile p a) (exposed p) := by
  intro h
  let p : Parameter := ⟨0,0,0⟩
  let d : Input p := ⟨Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,0,1⟩
  let x : Raw p := ⟨Fin.elim0,Fin.elim0⟩
  refine PlanGraph.refOnly (a := profile p a) (b := exposed p) d x ?_ ?_ ?_ (h p)
  · refine ⟨?_,fun _ k => Fin.elim0 k,fun _ k => Fin.elim0 k,fun _ i => Fin.elim0 i⟩
    norm_num [model,d,p,Fin.forall_fin_succ]
  · change WholeReference.feasible d x
    exact ⟨fun i => Fin.elim0 i,fun _ _ _ ⟨k,_⟩ => Fin.elim0 k,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  · rintro ⟨y,_⟩
    exact Fin.elim0 (y.2.2.1 0)
end
end LockerCompletion
#print axioms LockerCompletion.oneFlight
#print axioms LockerCompletion.separation
#print axioms LockerCompletion.repack
#print axioms LockerCompletion.graphProjection
#print axioms LockerCompletion.commonFlight
#print axioms LockerCompletion.mustDiffer
#print axioms LockerCompletion.publicDifference
#print axioms LockerCompletion.loopOk
#print axioms LockerCompletion.requiresDistance
#print axioms LockerCompletion.emptyDomain
