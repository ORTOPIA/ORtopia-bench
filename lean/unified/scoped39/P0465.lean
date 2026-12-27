/- Regret on a finite task can be decoded from average profit and the
   reference benchmark. Recovery of this coordinate is distinct from
   recovery of the policy or proof that the two primary optima coincide. -/
namespace Scope39
open Regret465 UniformStock
theorem reportedRegret :
    (∀ (d : UniformStock.Input), (WholeReference.model ()).accepts d →
      ∀ a : Rule, ((WholeReference.model ()).value d (UniformStock.Plan.adaptive a)).2 =
        benchmark d - d.periods * ((WholeReference.model ()).value d (UniformStock.Plan.adaptive a)).1) ∧
    (WholeReference.model ()).accepts testData ∧
    (∀ b : ℝ, ∃ x, (WholeReference.model ()).feasible testData x ∧
      ∀ y, (submitted ()).feasible testData y →
        b + ((submitted ()).value testData y).2 <
          ((WholeReference.model ()).value testData x).2) := by
  refine ⟨?_,good,?_⟩
  · intro d hd a
    have h : (d.periods : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hd.1)
    change benchmark d - total d a = benchmark d - d.periods * (total d a/d.periods)
    rw [mul_comm (d.periods : ℝ),div_mul_cancel₀ _ h]
  · intro b
    let t := max 0 (b - benchmark testData) + 1
    have ht : 0 ≤ t := add_nonneg (le_max_left _ _) zero_le_one
    refine ⟨UniformStock.Plan.adaptive (policy t),feasible t ht,?_⟩
    intro y _
    rw [reported]
    change b + 0 < benchmark testData - total testData (policy t)
    rw [totalValue]
    dsimp only [t]
    linarith [le_max_right (0:ℝ) (b - benchmark testData)]
end Scope39
#print axioms Scope39.reportedRegret

/- In the two-period finite task, the first price and order are zero.
   The second order is |1/e| at a first-period demand of 2+e. The raw
   integral returns zero on a nonintegrable expense. Every admissible
   reference policy incurs at least one unit of loss per period. -/
noncomputable section
namespace Scope39
open UniformStock MeasureTheory
set_option maxHeartbeats 5000000
set_option maxRecDepth 6400
def data : UniformStock.Input := ⟨.finite,2,0,2,0,1,0,1,4,0⟩
def order : Rule := fun h x => ⟨x + (if h.isEmpty then 0 else |(x+2)⁻¹|),0⟩
def claim : (submitted ()).Raw data :=
  (UniformStock.Plan.adaptive order,order,⟨0,0,fun _ => 0⟩,fun _ _ _ => True,
    expected data order,fun _ => 0,fun _ => 0,fun _ => 0)
theorem box (f : ℝ → ℝ) :
    (∫ e : ℝ, if -1 ≤ e ∧ e ≤ 1 then f e else 0) = ∫ e in Set.Icc (-1:ℝ) 1, f e := by
  rw [← integral_indicator measurableSet_Icc]
  simp only [Set.indicator,Set.mem_Icc]

theorem allowed : (submitted ()).feasible data claim := by
  refine ⟨?_,⟨trivial,fun _ _ _ _ _ => trivial⟩,?_,?_,?_,?_⟩
  · intro n h x _
    simp [claim,data,order]
    split <;> simp
  · intro n h x _
    cases n with
    | zero => simp [claim,expected]
    | succ n =>
      simp only [claim,expected,avg,profit,realCost,mean,data,
        Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,Nat.succ_sub_one]
      rw [box]
  · simp [data,claim]
  · simp [data]
  · simp [data]

theorem second (h : List UniformStock.Record) (x : ℝ) :
    expected data order 1 h x = -(if h.isEmpty then 0 else |(x+2)⁻¹|) - 4 := by
  simp [expected,avg,profit,realCost,mean,data,order,setIntegral_const,
    Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1 - -1),smul_eq_mul]
  ring

theorem bad : ¬ IntegrableOn (fun e : ℝ => -4 + (-|e⁻¹| - 4)) (Set.Icc (-1:ℝ) 1) := by
  intro good
  have h : IntegrableOn (fun e : ℝ => e⁻¹) (Set.Icc (-1:ℝ) 1) := by
    apply Integrable.mono' good.neg (measurable_id.inv.aestronglyMeasurable)
    filter_upwards with e
    simp only [Pi.neg_apply,Real.norm_eq_abs,id_eq]
    linarith [abs_nonneg e⁻¹]
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mpr h
  have no := intervalIntegrable_inv_iff.mp hi
  norm_num [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at no

theorem fake : ((submitted ()).value data claim).1 = 0 := by
  change expected data order 2 [] 0 / (↑(2:ℕ):ℝ) = 0
  rw [expected]
  simp only [second]
  have eq (e : ℝ) : 0 - (2 + e) + 2 = -e := by ring
  simp [profit,mean,order,realCost,avg,data,eq,inv_neg,integral_undef bad]

theorem bound (r : Rule) (n : ℕ) (h : List UniformStock.Record) (x : ℝ)
    (hr : implementable data r n h x) : expected data r n h x ≤ -(n:ℝ) := by
  induction n generalizing h x with
  | zero => simp [expected]
  | succ n ih =>
    rw [implementable] at hr
    obtain ⟨target,lo,hi,integ,tail⟩ := hr
    have c : IntegrableOn (fun _ : ℝ => -1 - (n:ℝ)) (Set.Icc (-data.halfWidth) data.halfWidth) :=
      integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
    have m := setIntegral_mono_on integ c measurableSet_Icc (by
      intro e he
      have v := ih _ _ (tail e he)
      have dem : mean data (r h x).price + e ≤ 3 := by
        have ee : e ≤ 1 := he.2
        simp [mean,data]
        linarith
      have money : (r h x).price * (mean data (r h x).price + e) ≤ 3 := (mul_le_mul_of_nonneg_left dem lo).trans (by
        simpa using (mul_le_mul_of_nonneg_right hi (by norm_num : (0:ℝ) ≤ 3)))
      dsimp only
      unfold profit
      have z : data.fixedCost = 0 := rfl
      simp only [z,ite_self,show data.purchaseCost = 1 from rfl,realCost,
        show data.closingBase = 4 from rfl,show data.closingRate = 0 from rfl,zero_mul]
      linarith only [target,v,money])
    rw [expected]
    unfold avg
    rw [setIntegral_const,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num [data]),
        smul_eq_mul] at m
    simp only [show data.halfWidth = 1 from rfl] at m ⊢
    refine (div_le_div_of_nonneg_right m (by norm_num : 0 ≤ (2:ℝ)*1)).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem valid :
    (WholeReference.model ()).accepts data ∧
    (WholeReference.model ()).sense = .max ∧ (submitted ()).sense = .max ∧
    (submitted ()).feasible data claim ∧ ((submitted ()).value data claim).1 = 0 ∧
    (∀ x, (WholeReference.model ()).feasible data x →
      ((WholeReference.model ()).value data x).1 ≤ -1) := by
  refine ⟨by norm_num [WholeReference.model,UniformStock.model,data],rfl,rfl,allowed,fake,?_⟩
  intro x hx
  cases x with
  | fixedCycle c => exact False.elim hx
  | adaptive r =>
    have h := bound r 2 [] 0 hx
    change expected data r 2 [] 0 / (↑(2:ℕ):ℝ) ≤ -1
    norm_num at h ⊢
    linarith
end Scope39
end
#print axioms Scope39.valid
