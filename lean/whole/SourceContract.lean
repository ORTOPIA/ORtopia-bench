import StrictExtension

/- A source contract states what an implementation must preserve. A refutation
   excludes every implementation satisfying it. For a closed submitted model
   this reduces exactly to the ordinary all-feasible graph comparison. -/
namespace SourceContract
open PlanGraph StrictExtension
set_option autoImplicit false
universe u
variable {P : Type u} {I Y V : P → Type}
abbrev Models (I Y V : P → Type) := ∀ p, ModelJudge.Model (I p) (Y p) (V p)
variable (g : Models I Y V)
def Matches (keep : Models I Y V → Prop) : Prop :=
  ∃ s, (∀ p, PlanGraph.Strict.AllFeasible (g p) (s p)) ∧ keep s

theorem matches_iff (keep : Models I Y V → Prop) :
    Matches g keep ↔ ∃ s, (∀ p, Equivalent (g p) (s p)) ∧ keep s := by
  apply exists_congr
  intro s
  exact and_congr (forall_congr' (fun _ => PlanGraph.Strict.allFeasible_iff)) Iff.rfl

theorem closed (s : Models I Y V) :
    Matches g (fun t => t = s) ↔ ∀ p, PlanGraph.Strict.AllFeasible (g p) (s p) := by
  constructor
  · rintro ⟨t,h,rfl⟩
    exact h
  · exact fun h => ⟨s,h,rfl⟩

theorem refute (keep : Models I Y V → Prop)
    (h : ¬ ∃ s, (∀ p, Equivalent (g p) (s p)) ∧ keep s) : ¬ Matches g keep :=
  fun yes => h ((matches_iff g keep).mp yes)

variable (f : ∀ p, Family (g p))
def FamilyBinding (s : Models I Y V) : Prop :=
  ∀ p, (f p).sense = (s p).sense ∧ Covers (f p) ∧
    ∀ d, (g p).accepts d → ∀ a, (f p).legal d a →
      ∀ y v, (f p).pairs d a y v ↔ Reachable (s p) d y v

theorem family_iff :
    Matches g (FamilyBinding g f) ↔ ∀ p, StrictExtension.Strict (f p) := by
  rw [matches_iff]
  constructor
  · rintro ⟨s,h,k⟩ p
    have hs := (k p).1.trans (h p).1.symm
    refine ⟨hs, (k p).2.1, fun d hd a ha => ⟨hs, fun y v => ?_⟩⟩
    exact ((k p).2.2 d hd a ha y v).trans ((h p).2 d hd y v).symm
  · intro h
    exact ⟨g, fun _ => ⟨rfl,fun _ _ _ _ => Iff.rfl⟩,
      fun p => ⟨(h p).1,(h p).2.1,fun d hd a ha => ((h p).2.2 d hd a ha).2⟩⟩
/- A marker can be emitted only with a proof of the corresponding polarity.
   Unknown is represented by the absence of an audited certificate. -/
inductive Certificate (claim : Prop) where
  | equivalent (proof : claim)
  | different (proof : ¬ claim)

def Certificate.label {claim : Prop} : Certificate claim → String
  | .equivalent _ => "strict-source:equivalent"
  | .different _ => "strict-source:different"

theorem label_sound {claim : Prop} (c : Certificate claim) :
    (c.label = "strict-source:equivalent" ↔ claim) ∧
    (c.label = "strict-source:different" ↔ ¬ claim) := by
  cases c with
  | equivalent h => simp [Certificate.label,h] <;> decide
  | different h => simp [Certificate.label,h] <;> decide
end SourceContract
#print axioms SourceContract.label_sound
#print axioms SourceContract.matches_iff
#print axioms SourceContract.closed
#print axioms SourceContract.refute
#print axioms SourceContract.family_iff
