import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace Availability104
-- Two generators A,B, one bus. Only B is available in both the base and the
-- single contingency. No lines or transformers. Load (1,0) in both states,
-- zero shunt, v = 1, phase = 0. Active and reactive ranges [1,2], [0,1].
-- B in fixed-voltage mode for the contingency, zero response signal. M=2.
-- (2.1q) sets the unavailable A to zero only in contingency states.
noncomputable section
def bus (p q v angle sp sn qp qn : ℝ) : Prop :=
  -- generator set at this bus is {B}
  p-1=sp-sn ∧ q-0=qp-qn ∧ 0 ≤ sp ∧ 0 ≤ sn ∧ 0 ≤ qp ∧ 0 ≤ qn ∧
  0 ≤ q ∧ q ≤ 1 ∧ 9/10 ≤ v ∧ v ≤ 11/10 ∧ angle=0
def response (p q v p0 v0 : ℝ) : Prop :=
  let a : ℝ := 1
  let h : ℝ := 0
  let l : ℝ := 0
  p = min 2 (max 1 (p0 + 1*0)) ∧ a+h+l=1 ∧ v=v0 ∧
  -(2*(1-a)) ≤ v-v0 ∧ v-v0 ≤ 2*(1-a) ∧
  1-2*(1-h) ≤ q ∧ q ≤ 1+2*(1-h) ∧ v ≤ v0+2*(1-h) ∧
  0-2*(1-l) ≤ q ∧ q ≤ 0+2*(1-l) ∧ v ≥ v0-2*(1-l)
def reference (A B pA pB qA qB incidentA incidentQA incidentB incidentQB fee : ℝ) : Prop :=
  -- Even impose the baseline setpoint limits on both units.
  1 ≤ A ∧ A ≤ 2 ∧ 1 ≤ B ∧ B ≤ 2 ∧ pA=A ∧ pB=B ∧ qA=0 ∧ qB=0 ∧
  incidentA=0 ∧ incidentQA=0 ∧ response incidentB incidentQB 1 B 1 ∧
  bus pB qB 1 0 0 0 0 0 ∧ bus incidentB incidentQB 1 0 0 0 0 0 ∧
  -- affine generation and violation costs are identities
  fee = A+B+(0+0)+(0+0)/1
theorem separation :
    reference 1 1 1 1 0 0 0 0 1 0 2 ∧
    ¬∃ A pA : ℝ, 1 ≤ A ∧ A ≤ 2 ∧ pA=A ∧ pA=0 := by
  constructor
  · norm_num [reference,bus,response]
  · rintro ⟨A,p,h,_,e,z⟩
    linarith
#print axioms separation
end
end Availability104