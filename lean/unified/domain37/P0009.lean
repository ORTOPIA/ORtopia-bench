set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6400
open WholeReference
open private WholeReference.bit from WholeReference
open scoped BigOperators
noncomputable section
namespace Domain37

-- One depot, one shelter with unit demand, one contingency mode.
-- The public model does not require the activation charge to be nonnegative.
-- A negative activation charge is bounded because activation is binary.
abbrev scenario : Parameter := ⟨0,1,1,1⟩
def instance9 (credit : ℝ) : Input scenario :=
  ⟨fun _ => none, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1,
   fun _ _ => 1, fun _ _ _ => 0, fun _ => 1, fun _ => -credit,
   fun _ _ => 1, fun _ _ => 1⟩

def ship (useMode : Bool) : Plan scenario :=
  ⟨fun _ _ => 0, fun _ _ => 1, fun _ _ => 0,
   fun _ _ _ => 1, fun _ _ => 0, fun _ _ => useMode⟩

theorem admitted (a : ℝ) : (model scenario).accepts (instance9 a) := by
  norm_num [model,instance9,scenario,N,Fin.forall_fin_one]

theorem feasible (a : ℝ) (useMode : Bool) :
    (model scenario).feasible (instance9 a) (ship useMode) := by
  dsimp only [model]
  cases useMode <;> norm_num [instance9,ship,scenario,N,I,J,L,Fin.forall_fin_one,WholeReference.bit]

theorem expense (a : ℝ) (x : Plan scenario) :
    (model scenario).value (instance9 a) x =
      x.inventory 0 0 + x.production 0 0 + (x.shortage 0 0 +
        (-a) * (Rescue.flag (x.activated 0 0) : ℝ)) := by
  refine (Rescue.identity (instance9 a) x).trans ?_
  rw [show (Finset.univ : Finset (N scenario)) = {0} from by decide, Finset.sum_singleton]
  norm_num [Rescue.cost, Rescue.weight, scenario, N, I, J, L, instance9]

theorem firstMinimum (a : ℝ) (ha : 0 < a) :
    ((model scenario).feasible (instance9 a) (ship true) ∧
      (model scenario).value (instance9 a) (ship true) = -a) ∧
    ∀ x, (model scenario).feasible (instance9 a) x →
      -a ≤ (model scenario).value (instance9 a) x := by
  refine ⟨⟨feasible a true, ?_⟩, ?_⟩
  · rw [expense]
    norm_num [ship, Rescue.flag]
  · intro x hx
    have b := (hx.1 0 0).2
    obtain ⟨c,_,e⟩ := (hx.2.1 0 0).2.2.2
    rw [expense]
    cases h : x.activated 0 0 <;> norm_num [Rescue.flag] <;> linarith

theorem secondMinimum (a : ℝ) :
    (∃ y, (_root_.submitted scenario).feasible (instance9 a) y ∧
      (_root_.submitted scenario).value (instance9 a) y = 0) ∧
    ∀ y, (_root_.submitted scenario).feasible (instance9 a) y →
      0 ≤ (_root_.submitted scenario).value (instance9 a) y := by
  constructor
  · let q : N scenario → ℝ := fun _ => 0
    have eq : ∀ i, q i = Rescue.cost (instance9 a) (ship false) i +
        Rescue.nextCost (instance9 a) q i := by
      intro i
      norm_num [Rescue.cost, Rescue.flag, Rescue.nextCost, q, instance9, ship, scenario, N, I, J, L]
    refine ⟨(ship false,q),Rescue.forward _ _ _ (feasible a false) (fun _ => le_rfl) eq,?_⟩
    rw [← Rescue.costEq _ (admitted a) _ _ eq]
    change (model scenario).value (instance9 a) (ship false) = 0
    rw [expense]
    norm_num [ship,Rescue.flag]
  · intro y hy
    dsimp only [_root_.submitted]
    exact Finset.sum_nonneg (fun i _ => ite_nonneg (hy.1.2.2.2 i) le_rfl)

theorem separation (a : ℝ) (ha : 0 < a) :
    (model scenario).accepts (instance9 a) ∧
    (∃ x, (model scenario).feasible (instance9 a) x ∧
      (model scenario).value (instance9 a) x = -a) ∧
    (∀ y, (_root_.submitted scenario).feasible (instance9 a) y →
      0 ≤ (_root_.submitted scenario).value (instance9 a) y) ∧
    (model scenario).sense = .min ∧ (_root_.submitted scenario).sense = .min ∧ -a < 0 :=
  ⟨admitted a,⟨ship true,(firstMinimum a ha).1⟩,(secondMinimum a).2,rfl,rfl,neg_lt_zero.mpr ha⟩

end Domain37
end
#print axioms Domain37.admitted
#print axioms Domain37.feasible
#print axioms Domain37.expense
#print axioms Domain37.firstMinimum
#print axioms Domain37.secondMinimum
#print axioms Domain37.separation
