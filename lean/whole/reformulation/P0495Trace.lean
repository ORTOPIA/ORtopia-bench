namespace ReplaySoundness
open TransitReplay
theorem traces {p : Parameter} (d : Input p) (s b : Bool) (w : World p) (xs : List (World p)) :
    RecordedDispatch.trace d s b w xs ↔ complete d s b w xs := by
  induction xs generalizing w with
  | nil => rfl
  | cons y ys ih =>
    rw [RecordedDispatch.trace, complete, ih, and_comm]
    apply and_congr_left
    intro _
    unfold RecordedDispatch.event step
    apply and_congr_right
    intro _
    cases nextEvent d w with
    | none => rfl
    | some e =>
      rcases e with ⟨t,src⟩
      cases src with
      | car i => rfl
      | queued i =>
        apply exists_congr
        intro msg
        apply and_congr_right
        intro _
        cases msg.kind <;> rfl
end ReplaySoundness

/-- All submitted histories, not just the two-state counterexample, must
    respect the dispatcher's clock, physical moves and relocation. -/
theorem effective (p : GParam) (d : GInput p) (x : (submitted p).Raw d)
    (hx : (submitted p).feasible d x) :
    (gold p).feasible d ((submitted p).observe d x) ∧
    (gold p).value d ((submitted p).observe d x) = (submitted p).value d x := by
  refine ⟨?_,rfl⟩
  intro s b
  obtain ⟨tail,h,ht⟩ := hx.1 s b
  change TransitReplay.complete d s b (TransitReplay.initial d) (x s b).tail
  rw [h]
  exact (ReplaySoundness.traces d s b _ _).mp ht
end
#print axioms effective
