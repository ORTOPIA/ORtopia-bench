import Upgrade

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
variable {p : GParam}
open Posting MeasureTheory Set
-- Decisions are functions of public sale history and time only.
abbrev Quote := (k : ℕ) → (Fin k → ℝ) → ℝ → ℝ
def emit (p : GParam) (f : Quote) : Plan p := ⟨fun k h _ t => f k h t⟩
def read (u : Plan p) : Quote := fun k h t => u.rate k h 0 t
def reference (p : GParam) : ModelJudge.Model (Input p) Quote ℝ where
  Raw := fun _ => Quote
  accepts := (model p).accepts
  feasible := fun d f => admissible d (emit p f)
  observe := fun _ f => f
  value := fun d f => earned d (emit p f)
  sense := .max
def entry (p : GParam) : ModelJudge.Model (Input p) Quote ℝ where
  Raw := (submitted p).Raw
  accepts := (submitted p).accepts
  feasible := (submitted p).feasible
  observe := fun _ x => read x.1
  value := (submitted p).value
  sense := (submitted p).sense
lemma transfer (d : Input p) (u : Plan p) (h : admissible d u) :
    admissible d (emit p (read u)) := by
  refine ⟨h.1,?_⟩
  intro k g t v
  exact ⟨(h.2 k g t v).1,fun _ => rfl,(h.2 k g t v).2.2⟩
lemma noSeed (d : Input p) (u : Plan p) (n : ℕ) :
    after d (emit p (read u)) n = after d u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [after,after,ih]
    rfl
lemma earns (d : Input p) (u : Plan p) : earned d (emit p (read u)) = earned d u := by
  unfold earned expected
  rw [noSeed]
theorem result (p : GParam) : PlanGraph.Equivalent (reference p) (entry p) ∧
    ∀ (d : Input p), (model p).accepts d → ∀ (u : Plan p) (V : Aux),
      (submitted p).feasible d (u,V) →
      ∀ k g a, valid d k g a →
        (∀ seed, u.rate k (fun i => g i.val) seed a = read u k (fun i => g i.val) a) ∧
        ∀ b ∈ Icc a d.horizon, sale d u k g a (Ioc a b) =
          ENNReal.ofReal (1 - Real.exp (-(∫ s in Ioc a b, l u k g s))) := by
  constructor
  · apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd f hf
      obtain ⟨V,hv,e⟩ := (premium hd (emit p f) _).mpr ⟨hf,rfl⟩
      exact ⟨(emit p f,V),hv,rfl,e⟩
    · rintro d hd ⟨u,V⟩ hv
      obtain ⟨h,e⟩ := (premium hd u _).mp ⟨V,hv,rfl⟩
      exact ⟨read u,transfer d u h,rfl,(earns d u).trans e⟩
  · intro d hd u V h k g a v
    have uok := ((reassemble hd u V).mp h).1
    exact ⟨(uok.2 k g a v).2.1,fun _ hb => survival hd uok v hb⟩
end R15
end
#check R15.result
#print axioms R15.result
