import WholeReference
import Mathlib.Tactic.NormNum
noncomputable section
open Queue
theorem twoClasses :
    action 2 (fun _ : Fin 2 => 2) (fun _ => 1) ∧
    ¬ action 2 (fun _ : Fin 2 => 2) (fun _ => 0) ∧
    ¬ action 2 (fun _ : Fin 2 => 2) (fun _ => 2) := by
  norm_num [action, Fin.sum_univ_two]
theorem rateWhenEmpty {m} (d : Data m) (i : Class m) :
    departure d (fun _ => 0) (fun _ => 0) i = 0 := by simp [departure]
#print axioms twoClasses
#print axioms rateWhenEmpty
end
