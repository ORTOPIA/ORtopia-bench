import Proof
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
set_option autoImplicit false
noncomputable section
namespace Original115

def fare (i : Fin 3) : ℝ := if i.val=0 then 24/10 else if i.val=1 then 28/10 else 33/10
def wage (i : Fin 2) : ℝ := if i.val=0 then 13/10 else 33/20
def encodeFare (r : ℝ) : Fin 3 := if r=24/10 then 0 else if r=28/10 then 1 else 2
def encodeWage (r : ℝ) : Fin 2 := if r=13/10 then 0 else 1
theorem decodeFare (r : ℝ) (h : r=24/10 ∨ r=28/10 ∨ r=33/10) :
    fare (encodeFare r) = r := by
  rcases h with rfl|rfl|rfl <;> norm_num [fare, encodeFare]
theorem decodeWage (r : ℝ) (h : r=13/10 ∨ r=33/20) :
    wage (encodeWage r) = r := by
  rcases h with rfl|rfl <;> norm_num [wage, encodeWage]
theorem inverse (i : Fin 3) (j : Fin 2) :
    encodeFare (fare i) = i ∧ encodeWage (wage j) = j := by
  fin_cases i <;> fin_cases j <;> norm_num [fare, wage, encodeFare, encodeWage]
  all_goals decide

def tag (i j : Fin 3) : Regime := ⟨i.val * 3 + j.val,by omega⟩
theorem tags (i j : Fin 3) :
    (tag i j).val / 3 = i.val ∧ (tag i j).val % 3 = j.val := by
  simp only [tag]
  omega
theorem total (s : Regime) : ∃ i j, tag i j = s := by
  refine ⟨⟨s.val / 3,by omega⟩,⟨s.val % 3,by omega⟩,?_⟩
  apply Fin.ext
  simp only [tag]
  omega

-- Report-only columns remain in the input record and never restrict a policy.
structure Record where
  mdp : Input ()
  fleet : Nat
  served : Hour → Regime → Action → ℝ
  orders : Hour → Regime → Fin 3 → ℝ
  idle : Hour → Regime → Fin 3 → ℝ
  busy : Hour → Regime → Fin 3 → ℝ
  previous : Hour → Regime → Fin 3 → ℝ

def inputRows (r : Record) := r.fleet = 180 ∧ (∀ t s a, 0 ≤ r.served t s a) ∧ legal r.mdp

theorem result (r : Record) (x : Decision ()) :
    ((inputRows r ∧ (model ()).feasible r.mdp x) ↔
     (inputRows r ∧ (submitted ()).feasible r.mdp x)) ∧
    (model ()).value r.mdp x = (submitted ()).value r.mdp x ∧
    (∀ a z, (encodeFare (fare (r.mdp.label a z).1),encodeWage (wage (r.mdp.label a z).2)) =
        r.mdp.label a z) := by
  refine ⟨and_congr_right (fun _ => (identical r.mdp x).symm),(firstOnly r.mdp x).symm,?_⟩
  intro a z
  exact Prod.ext (inverse _ (r.mdp.label a z).2).1 (inverse (r.mdp.label a z).1 _).2
end Original115
end
#check Original115.result
#print axioms Original115.result
#print axioms Original115.decodeFare
#print axioms Original115.decodeWage
#print axioms Original115.tags
#print axioms Original115.total
