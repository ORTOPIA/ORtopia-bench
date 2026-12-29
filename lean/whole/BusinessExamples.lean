import BusinessDecision

namespace BusinessExamples
open ModelJudge PlanGraph BusinessDecision
set_option autoImplicit false

-- A day code is reversed and a private witness is added. Preserve every day.
abbrev plan : Model Nat Bool Nat where
  Raw := fun _ => Bool
  accepts := fun _ => True
  feasible := fun _ _ => True
  observe := fun _ x => x
  value := fun m x => if x then m+1 else m
  sense := .min

abbrev encoded : Model Nat Bool Nat where
  Raw := fun _ => Bool × Nat
  accepts := fun _ => True
  feasible := fun _ _ => True
  observe := fun _ x => x.1
  value := fun m x => if !x.1 then m+1 else m
  sense := .min

abbrev flipDay : Adapter Nat Nat Bool Bool := ⟨id,fun _ x => !x⟩

theorem recoverAll : Effective plan encoded flipDay := by
  refine ⟨rfl,?_,?_⟩
  · intro m _ x _
    exact ⟨(!x,0),trivial,Bool.not_not x,by cases x <;> rfl⟩
  · intro m _ y _
    exact ⟨!y.1,trivial,rfl,rfl⟩

-- Models differ at M < 5 only. An explicit sufficient-M requirement matters.
abbrev bounded : Model Nat Bool Nat :=
  {plan with accepts := fun m => 5 ≤ m}

abbrev extraRow : Model Nat Bool Nat :=
  {plan with feasible := fun m _ => 5 ≤ m}

abbrev same : Adapter Nat Nat Bool Bool := ⟨id,fun _ => id⟩

theorem validBound : Effective bounded extraRow same := by
  exact ⟨rfl,fun _ h x _ => ⟨x,h,rfl,rfl⟩,fun _ _ y _ => ⟨y,trivial,rfl,rfl⟩⟩

theorem finiteBound : ¬ Effective plan extraRow same := by
  apply sourceOnly (a := plan) (b := extraRow) (e := same) 1 trivial false trivial
  rintro ⟨_,h,_⟩
  exact (by decide : ¬ 5 ≤ 1) h

abbrev cut : Model Nat Bool Nat :=
  {plan with feasible := fun _ x => x = false, accepts := fun _ => False}

theorem missingWorseDecision : ¬ Effective plan cut same := by
  apply sourceOnly (a := plan) (b := cut) (e := same) 5 trivial true trivial
  rintro ⟨y,h,f,_⟩
  exact Bool.false_ne_true (Eq.trans (Eq.symm h) f)

abbrev inflated : Model Nat Bool Nat :=
  {encoded with value := fun m x => (if !x.1 then m+1 else m) + x.2}

theorem slackCost : ¬ Effective plan inflated flipDay := by
  apply candidateOnly (a := plan) (b := inflated) (e := flipDay) 5 trivial (true,2) trivial
  rintro ⟨x,_,h,v⟩
  change x = false at h
  subst x
  exact (by decide : (5 : Nat) ≠ 7) v

end BusinessExamples

#print axioms BusinessDecision.all_pairs
#print axioms BusinessDecision.identity
#print axioms BusinessDecision.on_source
#print axioms BusinessDecision.validRelaxation
#print axioms BusinessDecision.sourceOnly
#print axioms BusinessDecision.candidateOnly
#print axioms BusinessDecision.sound
#print axioms BusinessDecision.refutation
#print axioms BusinessExamples.recoverAll
#print axioms BusinessExamples.validBound
#print axioms BusinessExamples.finiteBound
#print axioms BusinessExamples.missingWorseDecision
#print axioms BusinessExamples.slackCost

