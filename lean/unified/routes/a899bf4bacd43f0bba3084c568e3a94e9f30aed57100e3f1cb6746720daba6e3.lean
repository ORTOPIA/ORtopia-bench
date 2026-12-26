import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Exponential
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.Analysis.SpecialFunctions.Exponential
namespace Auto
open WholeReference Finset
variable {p : GParam}
theorem expo (z : ℝ) : exponential z = Real.exp z := by
  have sm := (NormedSpace.expSeries_div_hasSum_exp ℝ |z|).tendsto_sum_nat
  rw [← Real.exp_eq_exp_ℝ] at sm
  have m : Monotone (fun n => ∑ k ∈ range n, |z|^k/(k.factorial:ℝ)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (by positivity)
  have e := (isLUB_of_tendsto_atTop m sm).csSup_eq (Set.range_nonempty _)
  unfold exponential
  rw [e]
  by_cases a : z<0
  · rw [if_pos a,abs_of_neg a,Real.exp_neg,inv_inv]
  · rw [if_neg a,abs_of_nonneg (le_of_not_gt a)]

def kern (d : GInput p) (u v : Features) :=
  d.kernelScale * Real.exp (-(∑ i, ∑ j, (u i-v i)*d.metricInverse i j*(u j-v j))/2)
theorem symmetric (d : GInput p) (u v : Features) :
    kernel d u v = kern d v u := by
  unfold kernel kern
  rw [expo]
  have eq : (∑ i, ∑ j, (u i-v i)*d.metricInverse i j*(u j-v j)) =
      ∑ i, ∑ j, (v i-u i)*d.metricInverse i j*(v j-u j) := by
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; ring
  rw [eq]
def lookup (old : Fin 4 → ℝ) (seq : T p → ℝ) (t : T p) (i : Fin 4) :=
  (∑ e,if e.val+t.val=i.val then old e else 0) +
  ∑ l,if l.val+i.val+1=t.val then seq l else 0
def feat (d : GInput p) (x : Decision p) (t : T p) (i : Fin 4) : Features :=
  fun m => if m.val=0 then lookup d.oldHuman x.nominalHuman t i else
    lookup d.oldLast (fun l => x.speed l.castSucc (Fin.last _)) t i
theorem hist (d : GInput p) (x : Decision p) (t : T p) (i : Fin 4) :
    feat d x t i = lag d x t i := by
  unfold lag
  split
  · next h =>
    let oldT : T p := ⟨t.val-1-i.val,by omega⟩
    have step (a : Fin 4 → ℝ) (b : T p → ℝ) : lookup a b t i = b oldT := by
      unfold lookup
      rw [sum_eq_zero (s:=univ) (fun e _ => if_neg (show ¬ e.val+t.val=i.val by omega)),zero_add,
          sum_eq_single oldT]
      · exact if_pos (by dsimp [oldT]; omega)
      · intro l _ hl; exact if_neg (fun e => hl (Fin.ext (by dsimp [oldT]; omega)))
      · simp
    funext m
    simp only [feat,step,show m.val=0 ↔ m=0 from ⟨fun h => Fin.ext h,fun h => by rw [h];rfl⟩]
  · next h =>
    let oldT : Fin 4 := ⟨i.val-t.val,by omega⟩
    have step (a : Fin 4 → ℝ) (b : T p → ℝ) : lookup a b t i = a oldT := by
      unfold lookup
      rw [sum_eq_zero (s:=univ (α:=T p)) (fun l _ => if_neg (show ¬ l.val+i.val+1=t.val by omega)),add_zero,
          sum_eq_single oldT]
      · exact if_pos (by dsimp [oldT]; omega)
      · intro l _ hl; exact if_neg (fun e => hl (Fin.ext (by dsimp [oldT]; omega)))
      · simp
    funext m
    simp only [feat,step,show m.val=0 ↔ m=0 from ⟨fun h => Fin.ext h,fun h => by rw [h];rfl⟩]

def arStep (d : GInput p) (x : Decision p) (t : T p) :=
  ∑ i, (d.exogenous i * feat d x t i 1 - d.ar i * feat d x t i 0)
theorem arEq (d : GInput p) (x : Decision p) (t : T p) : arStep d x t =
    ∑ i, (-d.ar i*lag d x t i 0 + d.exogenous i*lag d x t i 1) := by
  unfold arStep
  apply sum_congr rfl; intro i _; rw [hist]; ring
def pred (d : GInput p) (v : Features) :=
  ∑ i, ∑ j, kern d (d.sample i) v*d.gramInverse i j*d.discrepancy j
def uncert (d : GInput p) (v : Features) :=
  d.kernelScale - ∑ i, ∑ j, kern d (d.sample i) v*d.gramInverse i j*kern d (d.sample j) v
theorem predict (d : GInput p) (v : Features) : pred d v = prediction d v := by
  simp only [pred,prediction,symmetric]
theorem variance (d : GInput p) (v : Features) : uncert d v = uncertainty d v := by
  have self : kernel d v v = d.kernelScale := by simp [kernel,expo]
  have eq (u : Features) : kern d u v = kernel d u v := by simp only [kernel,kern,expo]
  unfold uncert uncertainty
  rw [self]
  congr 1
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [symmetric d v (d.sample i),eq,eq]
def pack (x : Decision p) := (x.accel,x.pos,x.speed,x.nominalHuman,x.mean,x.variance)
theorem legal (d : GInput p) (hd : (gold p).accepts d) (x : Decision p) :
    (submitted p).feasible d (pack x) ↔ (gold p).feasible d x := by
  change ((∀ c,x.pos 0 c = d.startPos c ∧ x.speed 0 c = d.startSpeed c) ∧
    (((∃ i : T p, i.val=0 ∧ x.nominalHuman i=d.humanSpeed) ∧ x.mean 0=d.humanPos) ∧ x.variance 0=0) ∧
    (∀ t c,x.speed t.succ c = x.speed t.castSucc c+d.dt*x.accel t c ∧
      x.pos t.succ c = x.pos t.castSucc c+d.dt*x.speed t.castSucc c) ∧
    (∀ t,x.nominalHuman t = arStep d x t) ∧
    (∀ t, x.mean t.succ = x.mean t.castSucc+d.dt*(x.nominalHuman t+pred d (feat d x t 0)) ∧
      x.variance t.succ=x.variance t.castSucc+(d.dt*d.dt)*uncert d (feat d x t 0) ∧
      0 ≤ x.variance t.succ) ∧
    (∀ z c, d.loSpeed ≤ x.speed z c ∧ x.speed z c ≤ d.hiSpeed) ∧
    (∀ t c, d.loAccel ≤ x.accel t c ∧ x.accel t c ≤ d.hiAccel) ∧
    (∀ z, ∀ j : Fin p.extraCars, d.safeDistance ≤ x.pos z j.castSucc-x.pos z j.succ) ∧
    ∀ z, d.safeDistance+d.quantile*Real.sqrt (x.variance z) ≤ x.pos z (Fin.last _)-x.mean z) ↔ _
  simp only [arEq,hist,predict,variance, mul_add, ← add_assoc, ← pow_two]
  constructor
  · rintro ⟨ini,⟨⟨_,m⟩,v⟩,dyn,ar,pr,sp,ac,sa,q⟩
    refine ⟨ini,m,v,?_,?_,?_⟩
    · intro t c
      refine ⟨(sp t c).1,(sp t c).2,?_⟩
      intro j hj
      let k : Fin p.extraCars := ⟨j.val,by have hc := c.isLt; omega⟩
      have e : c = k.succ := Fin.ext hj.symm
      rw [e]
      exact sa t k
    · intro z
      refine ⟨?_,q z⟩
      cases z using Fin.cases with
      | zero => exact le_of_eq v.symm
      | succ t => exact (pr t).2.2
    · intro t
      exact ⟨fun c => ⟨(ac t c).1,(ac t c).2,dyn t c⟩,ar t,(pr t).1,(pr t).2.1⟩
  · rintro ⟨ini,m,v,sp,q,dyn⟩
    refine ⟨ini,⟨⟨?_,m⟩,v⟩,fun t c => ((dyn t).1 c).2.2,
      fun t => (dyn t).2.1,fun t => ⟨(dyn t).2.2.1,(dyn t).2.2.2,(q t.succ).1⟩,
      fun z c => ⟨(sp z c).1,(sp z c).2.1⟩,fun t c => ⟨((dyn t).1 c).1,((dyn t).1 c).2.1⟩,
      fun z j => (sp z j.succ).2.2 j.castSucc rfl,fun z => (q z).2⟩
    let z : T p := ⟨0,hd.1⟩
    refine ⟨z,rfl,?_⟩
    have i := hd.2.2.2.2.2.2.2.2.2.2
    rw [(dyn z).2.1,i]
    apply sum_congr rfl
    intro a _
    simp [lag,z]
theorem follow (d : GInput p) (x : Decision p) (t : T p) :
    d.followWeight * (∑ k : Fin p.extraCars, (x.speed t.succ k.castSucc - x.speed t.succ k.succ)^2) =
      ∑ c, ∑ j : Car p, if j.val+1=c.val then
        d.followWeight*(x.speed t.succ c-x.speed t.succ j)^2 else 0 := by
  rw [mul_sum,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.succ_ne_zero,Nat.add_one,if_false,sum_const_zero,zero_add]
  apply sum_congr rfl
  intro k _
  rw [sum_eq_single k.castSucc]
  · simp; ring_nf; simp
  · intro j _ hj
    exact (if_neg (fun e => hj (Fin.ext (by simpa using e))))
  · simp
theorem score (d : GInput p) (x : Decision p) :
    (submitted p).value d (pack x) = (gold p).value d x := by
  change d.accelWeight*(∑ i, ∑ j, x.accel i j*x.accel i j)+
    d.leadWeight*(∑ i : T p,(x.speed i.succ 0-d.reference i.succ)*(x.speed i.succ 0-d.reference i.succ))+
      d.followWeight*(∑ i : T p,∑ k : Fin p.extraCars,
        (x.speed i.succ k.castSucc-x.speed i.succ k.succ)*(x.speed i.succ k.castSucc-x.speed i.succ k.succ)) = _
  simp only [gold,model,← pow_two, mul_sum,sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro t _
  simpa only [mul_sum] using follow d x t
end Auto
open Auto
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    exact ⟨pack x,(legal d hd x).mpr hx,rfl,score d x⟩
  · rintro d hd ⟨u,y,v,z,m,b⟩ hx
    let a : WholeReference.Decision p := ⟨u,y,v,z,m,b⟩
    exact ⟨a,(legal d hd a).mp hx,rfl,(score d a).symm⟩
end
#print axioms Auto.expo
#print axioms Auto.hist
#print axioms Auto.predict
#print axioms Auto.variance
#print axioms Auto.legal
#print axioms Auto.score
#print axioms effective


theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
#print axioms R13exact
#check R13exact
#check Auto.expo
#check Auto.hist
#check Auto.predict
#check Auto.variance
#check Auto.legal
#check Auto.score
#check effective
