import Parameterized

/- Scope audit for the original P0092 bridge06 adapter, never a score.
   UI flags of the live public input hold 171 entries on false and 180
   on true. The historical adapter uses true for manuscript direction 1.
   A mechanical re-indexing fixes *this count check only*. It cannot
   identify either the recovery route or the control time by itself. -/
namespace RailScope92
noncomputable section
set_option autoImplicit false
open WholeReference
variable {p : GParam} {d : GInput p}
variable {beta : Fin 15} {lim : Bool → Nat}
variable {times : Bool → Nat → Fin 16 → ℝ}
variable {reference : Bool → Fin 16 → Fin 16 → ℝ → ℝ}
variable {initial : Bool → Fin 16 → Fin 16 → ℝ}
variable {stationary : Bool → Nat → Fin 32 → Bool}
variable {offset : ℝ}

theorem originalDomainsDisjoint
    (ok : (WholeReference.model p).accepts d) :
    ¬ externalInputs p d beta lim times reference initial stationary offset := by
  intro source
  have pub : (d.referenceEta true).length = 180 := ok.2.2.2.2.1
  have old : (d.referenceEta true).length = 171 := (source.2 true).1
  exact (by decide : (180 : ℕ) ≠ 171) (pub.symm.trans old)

-- Even if the count requirement is ignored, a direct flag match cannot
-- satisfy both initial-location requirements when both lists are nonempty.
theorem directControlClash (ok : (WholeReference.model p).accepts d)
    (ltF : 0 < (d.earliest false).length)
    (ltT : 0 < (d.earliest true).length)
    (locations : ∀ r, ∀ k : Fin (d.earliest r).length,
        d.initialLocation (d.disruptedCar r k.val) = if r then beta.val else beta.val + 1) :
    False := by
  have pubF : d.initialLocation (d.disruptedCar false 0) = 9 := ok.2.2.2.2.2.2.2.2.1 false 0 ltF
  have pubT : d.initialLocation (d.disruptedCar true 0) = 10 := ok.2.2.2.2.2.2.2.2.1 true 0 ltT
  have locF : d.initialLocation (d.disruptedCar false 0) = beta.val+1 := locations false ⟨0,ltF⟩
  have locT : d.initialLocation (d.disruptedCar true 0) = beta.val := locations true ⟨0,ltT⟩
  have nine : 9 = beta.val + 1 := pubF.symm.trans locF
  have ten : 10 = beta.val := pubT.symm.trans locT
  exact (by decide : (9 : Nat) ≠ 10 + 1) (nine.trans (congrArg Nat.succ ten.symm))

-- The only Boolean indexing of the two reference lists that can work.
theorem requiredIndex (ok : (WholeReference.model p).accepts d) (tag : Bool → Bool) :
    (∀ r : Bool, (d.referenceEta (tag r)).length = if r then 171 else 180) ↔
    ∀ r : Bool, tag r = !r := by
  have left : (d.referenceEta false).length = 171 := ok.2.2.2.1
  have right : (d.referenceEta true).length = 180 := ok.2.2.2.2.1
  constructor
  · intro h r
    have h' := h r
    cases r <;> cases x : tag _ <;> simp [x, left, right] at h' ⊢
  · intro h r
    rw [h r]
    cases r <;> assumption

/-- A local adapter for the header. It does not alter the official model.
    No demand, passenger queue, station clock or trajectory is fabricated. -/
def reindexHeader (d : GInput p) : GInput p :=
  { d with referenceEta := fun r => d.referenceEta (!r)
           earliest := fun r => d.earliest (!r)
           disruptedCar := fun r => d.disruptedCar (!r) }

theorem reversibleHeader (d : GInput p) : reindexHeader (reindexHeader d) = d := by
  simp only [reindexHeader, Bool.not_not]

-- The supplied, independent rows must agree on availability and clocks.
-- In particular, we do not assign either side of those equalities a value.
theorem reindexedExternalIff
    (ok : (WholeReference.model p).accepts d) :
    externalInputs p (reindexHeader d) 9 lim times reference initial stationary offset ↔
    (∀ r : Bool, ∀ i : Fin (d.earliest (!r)).length,
         d.available (d.disruptedCar (!r) i.val) = (d.earliest (!r)).get i) ∧
    (∀ r : Bool, ∀ i : Fin (d.referenceEta (!r)).length, ∀ j : Fin 16,
         j.val = (if r then 9 else 10) → times r i.val j = (d.referenceEta (!r)).get i) := by
  constructor
  · intro src
    exact ⟨fun r i => (src.1 r i).2, fun r => (src.2 r).2⟩
  · rintro ⟨ready, eta⟩
    constructor
    · intro r i
      refine ⟨?_,ready r i⟩
      have loc := ok.2.2.2.2.2.2.2.2.1 (!r) i.val i.isLt
      cases r <;> exact loc
    · intro r
      refine ⟨?_,eta r⟩
      cases r
      · exact ok.2.2.2.2.1
      · exact ok.2.2.2.1

end
end RailScope92
#print axioms RailScope92.originalDomainsDisjoint
#print axioms RailScope92.directControlClash
#print axioms RailScope92.requiredIndex
#print axioms RailScope92.reversibleHeader
#print axioms RailScope92.reindexedExternalIff
