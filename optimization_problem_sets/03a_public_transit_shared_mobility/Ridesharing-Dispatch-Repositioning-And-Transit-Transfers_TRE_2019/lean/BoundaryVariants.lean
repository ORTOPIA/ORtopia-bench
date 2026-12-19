import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
namespace TransitDispatchBoundary
-- Two otherwise identical direct-service options cost 11 and 13 after the
-- insertion. Their original routes both cost 10. Minimizing the two printed
-- expressions selects opposite options.
theorem oppositeSignsSelectOppositeVehicles :
    (11-10:ℝ)<13-10 ∧ (10-13:ℝ)<10-11 := by norm_num
-- For one server and no other customer waiting, (16) is
-- 1/rho^2 >= 1/(1-eta). At eta=3/4 there are multiple admissible values
-- under the inequality; only rho=1/2 among these attains the positive root.
theorem queueInequalityAloneDoesNotSelectRoot :
    1/(1/4:ℝ)^2 > 1/(1-3/4) ∧ 1/(1/2:ℝ)^2 = 1/(1-3/4) := by norm_num
-- With zero idle vehicles and two destinations, forcing every arc flow
-- to be positive rules out the all-zero feasible inventory balance.
theorem positiveArcFlowCannotRepresentAnEmptyDepot :
    (0+0:Nat)=0 ∧ ¬∃ x y : Nat, 0<x ∧ 0<y ∧ x+y=0 := by
  constructor
  · rfl
  · rintro ⟨x,y,hx,hy,h⟩
    omega
end TransitDispatchBoundary
