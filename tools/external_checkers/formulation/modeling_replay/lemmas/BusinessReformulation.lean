import ModelJudge

namespace BusinessReformulation
open ModelJudge
variable {I P V : Type}

/-- The data are supplied once by the original problem. Static validation is
    separate. The constraints here apply to decisions on that fixed input. -/
def Graph (m : Model I P V) (i : I) (plan : P) (objective : V) : Prop :=
  ∃ x : m.Raw i, m.feasible i x ∧ m.observe i x = plan ∧ m.value i x = objective

def Valid (legal : I → Prop) (ref sub : Model I P V) : Prop :=
  ref.sense = sub.sense ∧ ∀ i, legal i → ∀ p v, Graph ref i p v ↔ Graph sub i p v

def Lift (legal : I → Prop) (ref sub : Model I P V) : Prop :=
  ∀ i, legal i → ∀ x : ref.Raw i, ref.feasible i x →
    ∃ y : sub.Raw i, sub.feasible i y ∧ sub.observe i y = ref.observe i x ∧
      sub.value i y = ref.value i x

theorem transfers {L : I → Prop} {a b : Model I P V} :
    Valid L a b ↔ a.sense = b.sense ∧ Lift L a b ∧ Lift L b a := by
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs,?_,?_⟩
    · intro i hi x hx
      exact (h i hi _ _).mp ⟨x,hx,rfl,rfl⟩
    · intro i hi y hy
      exact (h i hi _ _).mpr ⟨y,hy,rfl,rfl⟩
  · rintro ⟨hs,f,g⟩
    refine ⟨hs,fun i hi p v => ⟨?_,?_⟩⟩
    · rintro ⟨x,hx,rfl,rfl⟩; exact f i hi x hx
    · rintro ⟨y,hy,rfl,rfl⟩; exact g i hi y hy

theorem dropsDomainTest {a b : Model I P V} (h:ModelJudge.Equivalent a b):
    Valid a.accepts a b := by
  refine ⟨h.1,?_⟩
  intro i hi p v
  have hb := (h.2.1 i).mp hi
  exact ⟨fun g=>((h.2.2 i p v).mp ⟨hi,g⟩).2, fun g=>((h.2.2 i p v).mpr ⟨hb,g⟩).2⟩

theorem acceptanceAloneCannotRefute (L decl:I→Prop) (m:Model I P V) :
    Valid L m {m with accepts:=decl} := ⟨rfl,fun _ _ _ _=>Iff.rfl⟩

inductive Witness (L : I → Prop) (a b : Model I P V) : Type where
  | sense (h : a.sense ≠ b.sense)
  | onlyRef (i:I) (hi:L i) (p:P) (v:V) (h:Graph a i p v) (missing:¬Graph b i p v)
  | onlySub (i:I) (hi:L i) (p:P) (v:V) (h:Graph b i p v) (missing:¬Graph a i p v)

theorem Witness.refutes {L:I→Prop} {a b:Model I P V} (w:Witness L a b) : ¬Valid L a b := by
  rintro ⟨sense,graphs⟩
  cases w with
  | sense h => exact h sense
  | onlyRef i hi p v h n=>exact n ((graphs i hi p v).mp h)
  | onlySub i hi p v h n=>exact n ((graphs i hi p v).mpr h)

def Best [LE V] (m:Model I P V) (i:I) (p:P) (v:V) : Prop :=
  Graph m i p v ∧ ∀ q w, Graph m i q w → match m.sense with
  | .min=>v≤w
  | .max=>w≤v
theorem sameBest [LE V] {L:I→Prop} {a b:Model I P V} (v:Valid L a b) :
    ∀ i,L i → ∀ p z,Best a i p z ↔ Best b i p z := by
  intro i hi p z
  simp only [Best,v.1,v.2 i hi]

#print axioms transfers
#print axioms dropsDomainTest
#print axioms acceptanceAloneCannotRefute
#print axioms Witness.refutes
#print axioms sameBest
end BusinessReformulation
