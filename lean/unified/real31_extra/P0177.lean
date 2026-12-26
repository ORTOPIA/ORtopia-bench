-- Raw graphs can differ even though optimal solutions map in both directions.
noncomputable section
open WholeReference
open Classical
attribute [local instance] Classical.propDecidable

theorem threshold31 (p : GParam) (d : GInput p) (h : (WholeReference.model p).accepts d) :
    (WholeReference.model p).sense = .min ∧ (submitted p).sense = .min ∧
    (∀ b : ℝ, (∃ x, (WholeReference.model p).feasible d x ∧ (WholeReference.model p).value d x ≤ b) ↔
      ∃ y, (submitted p).feasible d y ∧ (submitted p).value d y ≤ b) ∧
    (∀ v : ℝ, (∃ x, refMin p d x ∧ (WholeReference.model p).value d x = v) ↔
      ∃ y, draftMin p d y ∧ (submitted p).value d y = v) := by
  refine ⟨rfl,rfl,effective p d h,?_⟩
  intro v
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨hy,z⟩ := (optimumMap p d h x).1 hx
    exact ⟨_,hy,z.trans e⟩
  · rintro ⟨y,hy,e⟩
    obtain ⟨hx,z⟩ := (optimumMap p d h y).2 hy
    exact ⟨_,hx,z.trans e⟩

abbrev first31 : Operation 1 := ⟨none,[0],[],some 0⟩
abbrev last31 : Operation 1 := ⟨some 0,[],[],none⟩
def data31 : Input 1 := ⟨fun _ => 0,fun _ => 0,fun _ _ => 0,1,1,1,1,1,1⟩
def trip31 : Plan 1 := ⟨{first31,last31},fun _ => true⟩
theorem allowed31 : (WholeReference.model 1).accepts data31 := by
  change legal data31
  norm_num [legal,data31]
theorem offered31 : (WholeReference.model 1).feasible data31 trip31 := by
  change feasible data31 trip31
  refine ⟨?_,?_,?_,?_,?_,⟨last31,by simp [trip31],rfl⟩,rfl⟩
  · simp [trip31,first31,last31,allowed,data31]
  · intro v
    cases v with
    | none => exact ⟨first31,by simp [trip31],Or.inl rfl⟩
    | some i =>
      rw [Fin.eq_zero i]
      exact ⟨first31,by simp [trip31],Or.inr (Or.inl rfl)⟩
  · intro v; cases v with
    | none => decide
    | some i => rw [Fin.eq_zero i]; decide
  · intro v; cases v with
    | none => decide
    | some i => rw [Fin.eq_zero i]; decide
  · intro s no v hv _
    cases v with
    | none => exact (no hv).elim
    | some i =>
      rw [Fin.eq_zero i] at hv
      exact ⟨first31,by simp [trip31],no,hv⟩

theorem graph31 : ¬ (∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q)) := by
  intro h
  apply PlanGraph.refOnly (a := WholeReference.model 1) (b := submitted 1)
    data31 trip31 allowed31 offered31 _ (h 1)
  rintro ⟨y,hy,ob,_⟩
  change y = trip31 at ob
  subst y
  exact (((hy.1 first31 (by simp [trip31])).1.2 0 (by simp [first31])).2 rfl)
end

