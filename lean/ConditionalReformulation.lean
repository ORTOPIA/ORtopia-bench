import Reformulation

namespace ConditionalReformulation
variable {Rule P : Type} {I B V : P → Type}
abbrev Family (P : Type) (I B V : P → Type) :=
  (p : P) → ModelJudge.Model (I p) (B p) (V p)

def Fits (gold : Rule → Family P I B V) (candidate : Family P I B V) (r : Rule) : Prop :=
  ∀ p, Reformulation.Obligations (gold r p) (candidate p)

inductive Evidence (gold : Rule → Family P I B V) (candidate : Family P I B V) : Type where
  | all (proof : ∀ r, Fits gold candidate r)
  | none (refutations : ∀ r, ¬ Fits gold candidate r)
  | depends (r s : Rule) (positive : Fits gold candidate r) (negative : ¬ Fits gold candidate s)
  | unresolved

theorem fits_iff (gold : Rule → Family P I B V) (candidate : Family P I B V) (r : Rule) :
    Fits gold candidate r ↔ ∀ p, ModelJudge.Equivalent (gold r p) (candidate p) :=
  ⟨fun h p => (h p).equivalent, fun h p => Reformulation.obligations_iff_equivalent.mpr (h p)⟩

theorem depends_excludes_uniform (gold : Rule → Family P I B V) (candidate : Family P I B V)
    {r s : Rule} (a : Fits gold candidate r) (b : ¬ Fits gold candidate s) :
    (¬ ∀ v, Fits gold candidate v) ∧ (¬ ∀ v, ¬ Fits gold candidate v) :=
  ⟨fun h => b (h s), fun h => h r a⟩
end ConditionalReformulation
