import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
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
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.Topology.Algebra.InfiniteSum.Real
-- import Mathlib.Topology.Algebra.InfiniteSum.Ring
-- import Mathlib.Topology.Algebra.InfiniteSum.Constructions
open WholeReference
open scoped BigOperators
namespace Stock
variable {p : GParam} {d : GInput p} {m : Path p → ℝ}

theorem feasible (x : GPlan p) : (gold p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨b,init,step⟩
    refine ⟨b,fun h => ⟨init h,(b 0 h).2,sub_nonneg.mpr (init h)⟩,?_⟩
    intro i h
    let w : Path p := fun k => if e : k.val < i.val+1 then h ⟨k.val,e⟩ else h (Fin.last i.val)
    have a : prefixOf w i.succ = h := by
      funext k
      exact dif_pos k.isLt
    have z : prefixOf w i.castSucc = fun k => h k.castSucc := by
      funext k
      exact dif_pos (Nat.lt_succ_of_lt k.isLt)
    have g : w i.castSucc = h (Fin.last i.val) := dif_pos (Nat.lt_succ_self _)
    have q := step w i.castSucc i.succ rfl
    rw [a,z,g] at q
    exact sub_nonneg.mpr q
  · rintro ⟨b,init,step⟩
    refine ⟨b,fun h => (init h).1,?_⟩
    intro w s t eq
    let i : Fin p.precedingPeriods := ⟨s.val,by have := t.isLt; unfold Period at t; omega⟩
    have es : s = i.castSucc := rfl
    have et : t = i.succ := Fin.ext eq.symm
    rw [es,et]
    exact sub_nonneg.mp (step i (prefixOf w i.succ))

def agrees (w : Path p) (t : Period p) (h : History t) :=
  t.val ≤ p.precedingPeriods+1 ∧
    ∀ i : Fin t.val, ∀ j : Period p, i.val = j.val → h i = w j
theorem prefixLaw (w : Path p) (t : Period p) (h : History t) :
    agrees w t h ↔ prefixOf w t = h := by
  constructor
  · intro a
    funext i
    exact (a.2 i ⟨i.val,Nat.lt_trans i.isLt t.isLt⟩ rfl).symm
  · rintro rfl
    exact ⟨t.isLt.le,fun i j e => congrArg w (Fin.ext e)⟩

def prob (m : Path p → ℝ) (t : Period p) (h : History t) :=
  ∑' w : Path p, if agrees w t h then m w else 0
def event (m : Path p → ℝ) (t : Period p) (h : History t) (a : Demand p) :=
  ∑' w : Path p, if agrees w t h ∧ w t = a then m w else 0
def normalized (m : Path p → ℝ) := (∀ w, 0 ≤ m w ∧ m w ≤ 1) ∧ (∑' w,m w) = 1
def criterion (d : GInput p) (m : Path p → ℝ) :=
  normalized m ∧
  (∀ h : History (0 : Period p), prob m 0 h = 1) ∧
  (∀ t : Period p, (∑' w, ((w t).val : ℝ) * m w) = (d.mean:ℝ)) ∧
  ∀ i : Fin p.precedingPeriods, ∀ h : {h : History i.succ // prob m i.succ h > 0},
    (∑' a : Demand p, (a.val : ℝ) * (event m i.succ h.val a / prob m i.succ h.val)) =
      ((h.val (Fin.last i.val)).val : ℝ)

abbrev PrefixMap (p : GParam) := Path p → (t : Period p) → History t
def costs (d : GInput p) (x : GPlan p) (f : PrefixMap p) (w : Path p) : ℝ :=
  ∑ t : Period p, ((d.backorder:ℝ) * ((max ((w t).val - x t (f w t)) 0 : ℚ) : ℝ) +
    ((max (x t (f w t) - (w t).val) 0 : ℚ) : ℝ))

theorem objective (d : GInput p) (x : GPlan p) :
    (submitted p).value d x =
      sSup {z | ∃ f : PrefixMap p, (∀ w t, agrees w t (f w t)) ∧
        ∃ m : Path p → ℝ, criterion d m ∧ z = ∑' w, m w * costs d x f w} := by
  simp only [submitted,Set.mem_setOf_eq,criterion,prob,agrees,event,normalized,costs,and_assoc]
  try rfl

theorem serial {ι : Type} (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) (s : Summable f) :
    massSum f = ∑' i, f i := by
  apply IsLUB.csSup_eq
  · constructor
    · rintro _ ⟨u,rfl⟩
      exact sum_le_tsum u (fun i _ => h i) s
    · intro a b
      exact tsum_le_of_sum_le s (fun u => b ⟨u,rfl⟩)
  · exact ⟨_,∅,rfl⟩

theorem summ (h : normalized m) : Summable m := by
  by_contra no
  exact zero_ne_one ((tsum_eq_zero_of_not_summable no).symm.trans h.2)

theorem massLaw :
    ((∀ w,0 ≤ m w) ∧ (∀ S : Finset (Path p), (∑ w ∈ S,m w) ≤ 1) ∧ massSum m = 1) ↔
      normalized m := by
  constructor
  · rintro ⟨a,b,c⟩
    have s : Summable m := summable_of_sum_le a b
    rw [serial m a s] at c
    exact ⟨fun w => ⟨a w,(le_tsum s w (fun j _ => a j)).trans_eq c⟩,c⟩
  · intro h
    have n := fun w => (h.1 w).1
    exact ⟨n,fun S => (sum_le_tsum S (fun w _ => n w) (summ h)).trans_eq h.2,
      (serial m n (summ h)).trans h.2⟩




theorem bounded (n : ∀ w,0 ≤ m w) (s : Summable m) (f : Path p → ℝ) (U : ℝ)
    (h : ∀ w,0 ≤ f w ∧ f w ≤ U) :
    Summable (fun w => m w * f w) :=
  (s.mul_right U).of_nonneg_of_le (fun w => mul_nonneg (n w) (h w).1)
    (fun w => mul_le_mul_of_nonneg_left (h w).2 (n w))

theorem bound (a : Demand p) : 0 ≤ (a.val:ℝ) ∧ (a.val:ℝ) ≤ p.upper := by
  exact_mod_cast a.property

def subprob (m : Path p → ℝ) (t : Period p) (h : History t) (w : Path p) :=
  if agrees w t h then m w else 0
theorem subgood (a : normalized m) (t : Period p) (h : History t) :
    (∀ w,0 ≤ subprob m t h w) ∧ Summable (subprob m t h) := by
  have e (w : Path p) : 0 ≤ subprob m t h w ∧ subprob m t h w ≤ m w := by
    unfold subprob
    split <;> exact ⟨by first | exact le_rfl | exact (a.1 w).1, by first | exact le_rfl | exact (a.1 w).1⟩
  exact ⟨fun w => (e w).1,(summ a).of_nonneg_of_le (fun w => (e w).1) (fun w => (e w).2)⟩

theorem fiber (a : normalized m) (t : Period p) (h : History t) :
    (∑' v : Demand p, (v.val:ℝ) * (event m t h v / prob m t h)) =
      (∑' w, subprob m t h w * ((w t).val:ℝ)) / prob m t h := by
  obtain ⟨n,s⟩ := subgood a t h
  have q := bounded n s (fun w => ((w t).val:ℝ)) p.upper (fun w => bound (w t))
  have law := (q.hasSum.tsum_fiberwise (fun w => w t)).tsum_eq
  rw [← law,← tsum_div_const]
  apply tsum_congr
  intro v
  rw [mul_div_assoc',tsum_subtype ((fun w : Path p => w t) ⁻¹' {v}) (fun w => subprob m t h w * ((w t).val:ℝ)), event,← tsum_mul_left]
  apply congrArg (· / prob m t h)
  apply tsum_congr
  intro w
  simp only [Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,subprob]
  by_cases e : w t = v
  · simp [e,mul_comm]
  · simp [e]

theorem piece (a : normalized m) (t : Period p) (h : History t) (k : Period p) :
    massSum (fun w => if prefixOf w t = h then m w * ((w k).val:ℝ) else 0) =
      ∑' w, subprob m t h w * ((w k).val:ℝ) := by
  obtain ⟨n,s⟩ := subgood a t h
  have q := bounded n s (fun w => ((w k).val:ℝ)) p.upper (fun w => bound (w k))
  rw [← serial _ (fun w => mul_nonneg (n w) (bound (w k)).1) q]
  apply congrArg massSum
  funext w
  simp [subprob,prefixLaw,ite_mul]

theorem back (a : normalized m) (i : Fin p.precedingPeriods) (h : History i.succ) :
    (∑' w, subprob m i.succ h w * ((w i.castSucc).val:ℝ)) =
      prob m i.succ h * ((h (Fin.last i.val)).val:ℝ) := by
  unfold prob
  rw [← tsum_mul_right]
  apply tsum_congr
  intro w
  unfold subprob
  split
  · rename_i he
    rw [he.2 (Fin.last i.val) i.castSucc rfl]
  · simp



theorem means (a : normalized m) (t : Period p) :
    massSum (fun w => m w * ((w t).val:ℝ)) = ∑' w, ((w t).val:ℝ) * m w := by
  have q := bounded (fun w => (a.1 w).1) (summ a) (fun w => ((w t).val:ℝ)) p.upper (fun w => bound (w t))
  rw [serial _ (fun w => mul_nonneg (a.1 w).1 (bound (w t)).1) q]
  exact tsum_congr (fun w => mul_comm _ _)

theorem transfer (d : GInput p) (m : Path p → ℝ) : law d m ↔ criterion d m := by
  constructor
  · rintro ⟨nonneg,fin,total,all,step⟩
    have a := massLaw.mp (show (∀ w,0 ≤ m w) ∧ (∀ S : Finset (Path p), (∑ w ∈ S,m w) ≤ 1) ∧ massSum m = 1 from ⟨nonneg,fin,total⟩)
    refine ⟨a,?_,fun t => (means a t).symm.trans (all t),?_⟩
    · intro h
      have ok (w : Path p) : agrees w 0 h := ⟨Nat.zero_le _,fun i => Fin.elim0 i⟩
      simpa only [prob,if_pos (ok _)] using a.2
    · intro i h
      have g := step i.castSucc i.succ rfl h.val
      rw [piece a,piece a,back a] at g
      rw [fiber a,g,mul_comm]
      exact mul_div_cancel_right₀ _ (ne_of_gt h.property)
  · rintro ⟨a,_,marg,cond⟩
    obtain ⟨nonneg,fin,total⟩ := massLaw.mpr a
    refine ⟨nonneg,fin,total,fun t => (means a t).trans (marg t),?_⟩
    intro s t eq
    let i : Fin p.precedingPeriods := ⟨s.val,by have := t.isLt; unfold Period at t; omega⟩
    have es : s = i.castSucc := rfl
    have et : t = i.succ := Fin.ext eq.symm
    rw [es,et]
    intro h
    rw [piece a,piece a,back a]
    by_cases gt : 0 < prob m i.succ h
    · have g := cond i ⟨h,gt⟩
      dsimp only at g
      rw [fiber a] at g
      exact ((div_eq_iff gt.ne').mp g).trans (mul_comm _ _)
    · obtain ⟨n,u⟩ := subgood a i.succ h
      have z : prob m i.succ h = 0 := le_antisymm (not_lt.mp gt) (tsum_nonneg n)
      have each (w) : subprob m i.succ h w = 0 :=
        le_antisymm ((le_tsum u w (fun v _ => n v)).trans_eq z) (n w)
      simp [each,z]

theorem upper (ad : (gold p).accepts d) (x : GPlan p) (hx : admissible d x) (w : Path p) :
    0 ≤ pathCost d x w ∧ pathCost d x w ≤ ∑ _t : Period p, ((d.backorder*p.upper + p.upper:ℚ):ℝ) := by
  have one (t : Period p) :
      let val := x t (prefixOf w t)
      let cost := d.backorder * max ((w t).val-val) 0 + max (val-(w t).val) 0
      0 ≤ cost ∧ cost ≤ d.backorder * p.upper + p.upper := by
    dsimp only
    have b := hx.1 t (prefixOf w t)
    have c := (w t).property
    exact ⟨add_nonneg (mul_nonneg ad.2.1.le (le_max_right _ _)) (le_max_right _ _),
      add_le_add (mul_le_mul_of_nonneg_left (max_le (by linarith only [b.1,c.2]) ad.1.le) ad.2.1.le)
        (max_le (by linarith only [b.2,c.1]) ad.1.le)⟩
  unfold pathCost
  constructor
  · apply Finset.sum_nonneg
    intro t _
    exact Rat.cast_nonneg.mpr (one t).1
  · apply Finset.sum_le_sum
    intro t _
    exact Rat.cast_le.mpr (one t).2

theorem expected (ad : (gold p).accepts d) (x : GPlan p) (hx : admissible d x) (a : normalized m) :
    massSum (fun w => m w * pathCost d x w) = ∑' w, m w * costs d x prefixOf w := by
  have q := bounded (fun w => (a.1 w).1) (summ a) (pathCost d x) _ (upper ad x hx)
  rw [serial _ (fun w => mul_nonneg (a.1 w).1 (upper ad x hx w).1) q]
  apply tsum_congr
  intro w
  simp only [costs,pathCost,Rat.cast_add,Rat.cast_mul]

theorem equalValue (ad : (gold p).accepts d) (x : GPlan p) (hx : admissible d x) :
    (gold p).value d x = (submitted p).value d x := by
  rw [objective]
  dsimp only [gold,model]
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨m,hm,e⟩
    have a := (transfer d m).mp hm
    exact ⟨prefixOf,fun w t => (prefixLaw w t _).mpr rfl,m,a,e.trans (expected ad x hx a.1)⟩
  · rintro ⟨f,hf,m,hm,e⟩
    have same : f = prefixOf := by
      funext w t
      exact ((prefixLaw w t _).mp (hf w t)).symm
    subst f
    exact ⟨m,(transfer d m).mpr hm,e.trans (expected ad x hx hm.1).symm⟩
end Stock

theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d ad x h
    exact ⟨x,(Stock.feasible x).mp h,rfl,(Stock.equalValue ad x h).symm⟩
  · intro d ad x h
    have g := (Stock.feasible (d:=d) x).mpr h
    exact ⟨x,g,rfl,Stock.equalValue ad x g⟩
end
#print axioms Stock.feasible
#print axioms Stock.objective
#print axioms Stock.massLaw
#print axioms Stock.fiber
#print axioms Stock.transfer
#print axioms Stock.upper
#print axioms Stock.equalValue
#print axioms effective


#check effective

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
#print axioms R13exact
#check R13exact
#check Stock.feasible
#check Stock.objective
#check Stock.massLaw
#check Stock.fiber
#check Stock.transfer
#check Stock.upper
#check Stock.equalValue
#check effective
