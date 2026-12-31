namespace AppointmentDomain
open WholeReference PlanGraph AppointmentSlots
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {p : Parameter}

/-- Input declarations in_k and in_L of the manuscript. Keep the domain
    separate from the old AST whose feasible predicate contains no such guard. -/
def admitted (d : Input p) := 1 ≤ d.showups ∧ d.showups ≤ p ∧ 0 < d.horizon

theorem domain (d : Input p) (ok : (model p).accepts d) :
    ¬ admitted d ↔ d.showups = 0 ∨ d.horizon = 0 := by
  constructor
  · intro no
    by_cases z : d.showups = 0
    · exact Or.inl z
    exact Or.inr (le_antisymm (not_lt.mp (fun h => no ⟨Nat.pos_of_ne_zero z,ok.2.1,h⟩)) ok.2.2.1)
  · rintro (z|z) h
    · exact Nat.ne_of_gt h.1 z
    · exact ne_of_gt h.2.2 z

/-- Input coverage and graph preservation jointly. No plan is added when
    the manuscript does not admit a legal reference input. -/
theorem criterion (d : Input p) (ok : (model p).accepts d) :
    (admitted d ∧ ∀ x v, Reachable (refGraph p) d x v ↔ Reachable (candGraph p) d x v)
       ↔ ¬ (d.showups = 0 ∨ d.horizon = 0) := by
  rw [← domain d ok,not_not]
  exact ⟨And.left,fun h => ⟨h,pointwise d ok h.1⟩⟩

def toy (k : Nat) (l : ℝ) : Input 1 := ⟨k,l,1,fun _ => 1,1,fun _ => 1,fun _ => 1⟩
def schedule (present : Bool) : Plan 1 :=
  ⟨1,fun _ _ => true,fun i => if present then 0 else i.val,
    fun _ i => if present then i.val else 0,
    fun _ i => if present then 0 else i.val,fun _ => if present then 1 else 0,
    fun _ _ => false,fun _ _ _ => present,fun _ _ _ => false,
    fun _ _ l => decide (l.val = 1),fun _ _ l => decide (l.val = 1),
    fun _ _ => 1,fun _ _ _ => 0⟩

theorem zeroShows : (model 1).accepts (toy 0 1) ∧ ¬ admitted (toy 0 1) ∧
    Reachable (model 1) (toy 0 1) (schedule false) 1 := by
  refine ⟨by norm_num [model,toy],by norm_num [admitted,toy],schedule false,?_,rfl,rfl⟩
  dsimp only [toy,schedule,model]
  norm_num [bit,atPosition,patientPresent,served,weightedService,scheduledValue,
    Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,castSlot,Fin.val_zero,Fin.val_succ,lastSlot,B,I]
  all_goals decide

theorem zeroHorizon : (model 1).accepts (toy 1 0) ∧ ¬ admitted (toy 1 0) ∧
    Reachable (model 1) (toy 1 0) (schedule true) 1 := by
  refine ⟨by norm_num [model,toy],by norm_num [admitted,toy],schedule true,?_,rfl,rfl⟩
  dsimp only [toy,schedule,model]
  norm_num [bit,atPosition,patientPresent,served,weightedService,scheduledValue,
    Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,castSlot,Fin.val_zero,Fin.val_succ,lastSlot,B,I]
  all_goals decide
end
end AppointmentDomain
#print axioms AppointmentDomain.domain
#print axioms AppointmentDomain.criterion
#print axioms AppointmentDomain.zeroShows
#print axioms AppointmentDomain.zeroHorizon
