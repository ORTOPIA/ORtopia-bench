import Submission
import PlanGraph
set_option linter.unusedVariables false
set_option maxRecDepth 3600
open WholeReference
open scoped BigOperators
noncomputable section

def b (z : Bool) : ℝ := if z then 1 else 0
theorem binary (z : Bool) : b z = 0 ∨ b z = 1 := by cases z <;> simp [b]
theorem lebit (z y : Bool) : b z ≤ b y ↔ (z = true → y = true) := by
  cases z <;> cases y <;> simp [b]
theorem zerobit (z : Bool) : b z = 0 ↔ z = false := by cases z <;> simp [b]

variable {p : Parameter} (d : Input p) (x : Decision p)
def mask : Plan p := ⟨x.plan.assigned,
    fun i j t w => decide (t ∈ d.times) && x.plan.starts i j t w⟩
def liftX : (submitted p).Raw d :=
    ⟨mask d x,x.finish,fun w i => x.machineFinish i w⟩

theorem inside (i j t w) (ht : t ∈ d.times) :
    (mask d x).starts i j t w = x.plan.starts i j t w := by simp [mask,ht]

theorem agree : feasible d x ↔ (submitted p).feasible d (liftX d x) := by
  have ass (j) : ((∑ i, if x.plan.assigned i j then 1 else 0 : Nat) = 1) ↔
      ((∑ i, b ((mask d x).assigned i j)) = 1) := by
    rw [← Nat.cast_inj (R:=ℝ)]
    simp [mask,b,Nat.cast_sum]
  have start (j w) : ((∑ i, ∑ t ∈ d.times, if x.plan.starts i j t w then 1 else 0 : Nat) = 1) ↔
      (∑ i, ∑ t ∈ d.times, b ((mask d x).starts i j t w)) = 1 := by
    rw [← Nat.cast_inj (R:=ℝ)]
    simp only [Nat.cast_sum,Nat.cast_one]
    apply iff_of_eq
    congr 1
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun t ht => ?_))
    rw [inside d x i j t w ht]
    simp [b]
  have cap (i t w) :
      (∑ j, ∑ u ∈ d.times,
        if x.plan.starts i j u w = true ∧ u ≤ t ∧ (t : ℝ) < (u : ℝ) + d.processing i j w
        then d.demand i j else 0) =
      (∑ j, ∑ u ∈ d.times, d.demand i j *
        (if (u : ℝ) ≤ (t : ℝ) ∧ (u : ℝ) + d.processing i j w > (t : ℝ) then
          b ((mask d x).starts i j u w) else 0)) := by
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun u hu => ?_))
    rw [inside d x i j u w hu]
    cases h : x.plan.starts i j u w <;> simp [b,mul_ite,gt_iff_lt]
  have finish (i j w) :
      (∑ t ∈ d.times, if x.plan.starts i j t w then (t:ℝ) + d.processing i j w else 0) =
      (∑ t ∈ d.times, ((t:ℝ) + d.processing i j w) * b ((mask d x).starts i j t w)) := by
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [inside d x i j t w ht]
    simp [b,mul_ite]
  have linked (i j t w) (ht : t ∈ d.times) :
      b ((mask d x).starts i j t w) ≤ b ((mask d x).assigned i j) ↔
        (x.plan.starts i j t w = true → x.plan.assigned i j = true) := by
    rw [lebit,inside d x i j t w ht]; rfl
  have early (i j t w) (ht : t ∈ d.times) :
      b ((mask d x).starts i j t w) = 0 ↔ x.plan.starts i j t w = false := by
    rw [zerobit,inside d x i j t w ht]
  unfold feasible
  simp only [ass,start,cap,finish]
  constructor
  · rintro ⟨a,m,f,l,s,c,e,h,n⟩
    refine ⟨fun _ _ => binary _,a,fun _ _ _ _ _ => binary _,fun w j => s j w,
      fun w i j t ht => (linked i j t w ht).mpr (l i j t ht w),
      fun w i j t ht hr => (early i j t w ht).mpr (e i j t ht hr w),
      fun w i t ht => c i t ht w,h,fun w i j => f i j w,
      fun w i => n i w,fun w i => m i w,?_⟩
    intro w i j t ht
    change (mask d x).starts i j t w = false
    simp [mask,ht]
  · rintro ⟨_,a,_,s,l,e,c,h,f,n,m,_⟩
    exact ⟨a,fun i w => m w i,fun i j w => f w i j,
      fun i j t ht w => (linked i j t w ht).mp (l w i j t ht),
      fun j w => s w j, fun i t ht w => c w i t ht,
      fun i j t ht hr w => (early i j t w ht).mp (e w i j t ht hr),
      h,fun i w => n w i⟩

theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := WholeReference.model p)
    (b := submitted p) rfl ?_ ?_
  · intro d _ x h
    exact ⟨liftX d x,(agree d x).mp h,rfl,rfl⟩
  · intro d _ y h
    rcases y with ⟨z,f,m⟩
    let r : Decision p := ⟨z,f,fun i w => m w i⟩
    have clip : mask d r = z := by
      have starts : (mask d r).starts = z.starts := by
        funext i j t w
        by_cases ht : t ∈ d.times
        · exact inside d r i j t w ht
        · have outside : z.starts i j t w = false := h.2.2.2.2.2.2.2.2.2.2.2 w i j t ht
          simp [mask,ht,outside]
      exact congrArg (fun a => Plan.mk z.assigned a) starts
    refine ⟨r,(agree d r).mpr ?_,clip,rfl⟩
    unfold liftX
    rw [clip]
    exact h

#print axioms verified
