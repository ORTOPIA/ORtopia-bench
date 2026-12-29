import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
set_option linter.unusedVariables false
set_option maxRecDepth 3600

namespace GLM74
open WholeReference Classical
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev p : Parameter := ⟨1,1,1⟩
def d : Input p :=
  ⟨fun _ _ => 0,fun _ _ => 0,fun _ => 0,fun a => a 0 = 1,fun b => b=0,1,1,0⟩
def witness : Audit74.Choice ℝ 1 1 := ⟨fun _ => 1,0,1,0,fun _ => 0,fun _ => 0,0⟩

/-- A local unfolding of the private real square root in WholeReference.
The change step in witnessLegal below is checked by definitional equality. -/
def root (v : ℝ) : ℝ :=
  if h : ∃ r : ℝ, 0 ≤ r ∧ r * r = v then Classical.choose h else 0

theorem root_of_square (r : ℝ) (hr : 0 ≤ r) : root (r*r) = r := by
  have ex : ∃ a : ℝ, 0 ≤ a ∧ a*a = r*r := ⟨r,hr,rfl⟩
  rw [root, dif_pos ex]
  have hs := Classical.choose_spec ex
  nlinarith [hs.1, hs.2]

theorem accepted : (model p).accepts d := by
  change 0 < (1:Nat) ∧ 0 < (1:Nat) ∧ 0 < (1:Nat)
  decide

theorem witnessLegal : (model p).feasible d witness := by
  change Audit74.reference root d witness
  have h0 : root 0 = 0 := by simpa using root_of_square 0 le_rfl
  have h4 : root 4 = 2 := by
    convert root_of_square 2 (by norm_num) using 2
    norm_num
  norm_num [Audit74.reference, Audit74.sq, Audit74.total, Audit74.dist2,
    p,d,witness,h0,h4]

theorem witnessValue : (model p).value d witness = 1 := by
  change Audit74.referenceCost (fun n => (n : ℝ)) d witness = 1
  norm_num [d,p,witness,Audit74.referenceCost,Audit74.total]

/-- All candidate lifts are excluded, not just the one with w = 0.
Matching value forces λ ≤ 1. The first cone implies 1 ≤ λ(1-w). -/
theorem excluded :
    ¬ PlanGraph.Reachable (submitted p) d ((model p).observe d witness)
      ((model p).value d witness) := by
  rw [witnessValue]
  rintro ⟨⟨⟨⟨a,b⟩,lam,v⟩,⟨ev,link⟩,w⟩,hf,_,hv⟩
  obtain ⟨ha,_,hlam,_,hl,⟨hw,hw'⟩,heq,hcone,_⟩ := hf
  change a 0 = 1 at ha
  have hlink := hl 0
  have hdef := heq 0
  change (1:ℝ)*lam + 1*v + 1/(↑(1:ℕ) : ℝ) * (∑ i : Fin 1, ev i) = 1 at hv
  norm_num [d,p,submitted] at hdef hv hlink hlam hw hw' hcone ha
  rw [ha] at hcone
  have bound : lam ≤ 1 := by linarith
  have lhs : 0 ≤ (2 * (1:ℝ))^2 + (1-w-lam)^2 := by positivity
  have sq := pow_le_pow_left (Real.sqrt_nonneg _) hcone 2
  rw [Real.sq_sqrt lhs] at sq
  nlinarith [mul_nonneg (sub_nonneg.mpr bound) (sub_nonneg.mpr hw'.le)]

theorem different : ¬ PlanGraph.Equivalent (model p) (submitted p) :=
  PlanGraph.refOnly d witness accepted witnessLegal excluded

theorem notEquivalent : ¬ (∀ m : Parameter, PlanGraph.Equivalent (model m) (submitted m)) :=
  fun h => different (h p)

end
end GLM74

theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := GLM74.notEquivalent
#print axioms verified
