import Init

/- A description with an additional index may be represented by a common
   table exactly when all visible entries agree along that index. -/
namespace IndexProjection

variable {Cargo Path Arc : Type}

def Representable (admissible : Cargo → Path → Bool) (onArc : Cargo → Path → Arc → Bool) : Prop :=
  ∃ uses : Path → Arc → Bool, ∀ k p a, admissible k p = true → onArc k p a = uses p a

theorem representable_iff (admissible : Cargo → Path → Bool) (onArc : Cargo → Path → Arc → Bool) :
    Representable admissible onArc ↔
      ∀ k l p a, admissible k p = true → admissible l p = true → onArc k p a = onArc l p a := by
  constructor
  · rintro ⟨uses, agrees⟩ k l p a hk hl
    exact (agrees k p a hk).trans (agrees l p a hl).symm
  · intro consistent
    letI : DecidablePred (fun p => ∃ k, admissible k p = true) :=
      fun p => Classical.propDecidable (∃ k, admissible k p = true)
    let uses : Path → Arc → Bool := fun p a =>
      if h : ∃ k, admissible k p = true then onArc (Classical.choose h) p a else false
    refine ⟨uses, ?_⟩
    intro k p a hk
    have available : ∃ l, admissible l p = true := ⟨k, hk⟩
    dsimp only [uses]
    rw [dif_pos available]
    exact consistent k (Classical.choose available) p a hk (Classical.choose_spec available)

end IndexProjection
