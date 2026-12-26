import Current
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Traffic36
open WholeReference Traffic R20Probe

-- The witness uses ordinary vehicles. Keep the public orientation of
-- gapLeft and gapRight. Recomputing the safety flags changes no data.
theorem prepared : R15.prepare d = d := by
  have hs : (fun (v : Car p) (a : Action) =>
      @decide (Traffic.safe d v a 0) (Classical.propDecidable _)) = d.preSafe := by
    funext v a
    simp [Traffic.safe, d]
  have hv : (fun (v : Car p) (_ : Action) =>
      @decide (d.speed v ≥ d.changeSpeed) (Classical.propDecidable _)) = d.preSpeed := by
    funext v a
    simp [d]
  unfold R15.prepare
  rw [show (fun v : Car p => if d.cav v then d.targets v else {d.lane v}) = d.targets from rfl]
  congr 1

theorem admissible : R15.valid d := by
  unfold R15.valid
  rw [prepared]
  exact ⟨legal,by norm_num [d]⟩

theorem sameInput :
    ∃ t : Input p, R15.valid t ∧ coherent t ∧ R15.prepare t = t ∧
      (model p).accepts t ∧ (∃ x, (_root_.submitted p).feasible t x) ∧
      ¬ ∃ y, (model p).feasible t y :=
  ⟨d,admissible,consistent,prepared,checked⟩

end Traffic36
end
#print axioms Traffic36.prepared
#print axioms Traffic36.admissible
#print axioms Traffic36.sameInput
