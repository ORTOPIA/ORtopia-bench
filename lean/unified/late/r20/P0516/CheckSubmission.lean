import Submission
open WholeReference
theorem exactRevenue (p : Parameter) (d : Input p) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by rfl
theorem divergentRevenue (p : Parameter) (d : Input p) (x : Plan p)
    (f : p.Omega → ℝ) (h : (model p).value d x = SignedIntegral.integral d.law f)
    (hb : SignedIntegral.pos d.law f ≠ ⊤) (hn : SignedIntegral.neg d.law f = ⊤) :
    (submitted p).value d x = ⊥ := by
  rw [←exactRevenue, h]
  simp [SignedIntegral.integral,SignedIntegral.difference,hn,hb]
#print axioms exactRevenue
#print axioms divergentRevenue
