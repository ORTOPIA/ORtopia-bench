namespace SignedMaintenance
open WholeReference PlanGraph MaintenanceCuts
open scoped BigOperators
noncomputable section
set_option autoImplicit false
variable {p : Parameter}

def exclusion (x y : Schedule p) : Prop :=
  (↑(∑ i, if x i = y i then 1 else 0 : Nat) : Int) ≤ (p.maintained : Int) - 1

def noCover (x y : Schedule p) (b : Bool) : Prop :=
  (↑(∑ i, if b then (if y i ≤ x i then 1 else 0) else (if x i = y i then 1 else 0) : Nat) : Int)
    ≤ (p.maintained : Int) - 1

theorem exclusionIff (x y : Schedule p) : exclusion x y ↔ x ≠ y := by
  unfold exclusion
  rw [signed,forbidden (fun i => x i = y i)]
  constructor
  · rintro ⟨i,ne⟩ e
    exact ne (congrFun e i)
  · intro ne
    by_contra h
    exact ne (funext fun i => Classical.byContradiction fun hi => h ⟨i,hi⟩)

theorem noCoverIff (x y : Schedule p) (b : Bool) :
    noCover x y b ↔ ∃ i, if b then x i < y i else x i ≠ y i := by
  unfold noCover
  rw [signed]
  cases b
  · simpa using forbidden (fun i => x i = y i)
  · simpa only [if_true,not_le] using forbidden (fun i => y i ≤ x i)

/-- The two signed cuts; all other conditions, observations, data and
    objective retain the submitted definitions. This describes the integer
    reading outside the manuscript's explicit nonempty-equipment domain. -/
def withSignedCuts (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {submitted p with feasible := fun d x =>
    (∀ y ∈ d.bad, exclusion x.schedule y) ∧
    (∀ j, noCover x.schedule (d.cover j) (d.extended j)) ∧
    (∀ k, d.lower k ≤ x.recourse k) ∧
    (∀ r, d.constant r + (∑ h, d.assignCoef r h (x.schedule h)) ≤
      ∑ k, d.recourseCoef r k * x.recourse k)}

theorem signedConstraints (d : Input p) (x : Plan p) :
    (withSignedCuts p).feasible d x ↔ (model p).feasible d x := by
  constructor
  · rintro ⟨a,b,c,e⟩
    exact ⟨fun m => (exclusionIff _ _).mp (a _ m) rfl,fun j => (noCoverIff _ _ _).mp (b j),c,e⟩
  · rintro ⟨a,b,c,e⟩
    refine ⟨?_,fun j => (noCoverIff _ _ _).mpr (b j),c,e⟩
    intro y m
    exact (exclusionIff _ _).mpr (fun e => a (e.symm ▸ m))

theorem integerGraph (p : Parameter) : Equivalent (model p) (withSignedCuts p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d _ x hx
    exact ⟨x,(signedConstraints d x).mpr hx,rfl,rfl⟩
  · intro d _ x hx
    exact ⟨x,(signedConstraints d x).mp hx,rfl,rfl⟩

theorem agreesOnSource (h : 0 < p.maintained) (d : Input p) (x : Plan p) :
    (withSignedCuts p).feasible d x ↔ (submitted p).feasible d x :=
  (signedConstraints d x).trans (constraints d h x).symm

/-- A zero-component schedule is unique. The old natural subtraction drops
    every forbidden schedule and every covering condition at that boundary. -/
theorem zeroCriterion (h : p.maintained = 0) (d : Input p) (x : Plan p) :
    (model p).feasible d x ↔
    (submitted p).feasible d x ∧ d.bad = ∅ ∧ p.reliabilityCuts = 0 := by
  haveI : IsEmpty (Component p) := ⟨fun i => by have b := i.isLt; unfold Component at *; omega⟩
  have unique : ∀ y : Schedule p, y = x.schedule :=
    fun _ => funext fun i => isEmptyElim i
  constructor
  · rintro ⟨bad,cuts,lo,k⟩
    have empty : d.bad = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr
      (fun y hy => bad (unique y ▸ hy))
    have z : p.reliabilityCuts = 0 := Nat.eq_zero_of_not_pos (fun pos =>
      (cuts ⟨0,pos⟩).elim fun i _ => isEmptyElim i)
    refine ⟨⟨?_,lo,?_,?_,k⟩,empty,z⟩
    · intro i; exact isEmptyElim i
    · intro y hy; simp [empty] at hy
    · intro j; have := j.isLt; omega
  · rintro ⟨⟨_,lo,_,_,k⟩,bad,z⟩
    refine ⟨by simp [bad],?_,lo,k⟩
    intro j; have := j.isLt; omega
/-- A legal zero-device input with one period and one scenario. It is
    feasible in the public model. The source's N≥1 excludes this case
    independently of the interpretation of subtraction. -/
abbrev noneP : Parameter := ⟨0,0,0,1,0,0⟩
def noneX : Plan noneP := ⟨fun i => Fin.elim0 i,fun _ => 0⟩
def noneD : Input noneP := ⟨fun _ => 1,fun _ _ _ => 0,fun _ => 0,1,fun _ => false,
    fun _ _ => 0,fun _ _ => false,∅,fun i => Fin.elim0 i,fun _ => false,
    fun _ _ _ => 0,fun _ _ => 0,fun _ => 0⟩
theorem emptyInput : (model noneP).accepts noneD ∧ ¬ 0 < noneP.maintained ∧
    Reachable (model noneP) noneD noneX 0 := by
  refine ⟨?_,by decide,noneX,?_,rfl,?_⟩
  · dsimp only [model,legal,noneP,noneD]
    norm_num [reliability,Scenario,Component,UnitId,Schedule,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · change feasible noneD noneX
    simp [feasible,noneD,noneX,noneP]
  · dsimp only [model]
    simp [noneD,noneX,noneP]
end
end SignedMaintenance
#print axioms SignedMaintenance.exclusionIff
#print axioms SignedMaintenance.noCoverIff
#print axioms SignedMaintenance.signedConstraints
#print axioms SignedMaintenance.integerGraph
#print axioms SignedMaintenance.agreesOnSource
#print axioms SignedMaintenance.zeroCriterion
#print axioms SignedMaintenance.emptyInput
