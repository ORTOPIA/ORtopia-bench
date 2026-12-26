import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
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
open WholeReference
open scoped BigOperators
variable {p : GParam}
-- The submitted correction uses log(1-a). The interface stores -log(1-a).
def signed (d : GInput p) : GInput p := {d with logLoss := fun s => -d.logLoss s}
def adapted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {submitted p with feasible := fun d x => (submitted p).feasible (signed d) x
                    value := fun d x => (submitted p).value (signed d) x}
theorem sign (d : GInput p) (h : (gold p).accepts d) (s : Site) :
    0 < d.logLoss s / d.serviceStandard s := by
  obtain ⟨a,_,b,w⟩ := h.2.2.2.2.2.1 s
  have m : d.serviceProbability s ≤ d.logLoss s := by
    apply w.1
    exact ⟨1,by norm_num⟩
  exact div_pos (a.trans_le m) b
theorem rawConflict (d : GInput p) (h : (gold p).accepts d) (x : GPlan p) :
    ¬ (submitted p).feasible d x := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,staff,_⟩
  exact (sign d h 0).not_le (staff 0 0).2.le

def box (γ u v s a c : ℝ) :=
  (a ≤ u ∧ u ≤ c) ∧ (γ*a*s ≤ v ∧ v ≤ γ*c*s) ∧
    (γ*(c*s+u-c) ≤ v ∧ v ≤ γ*(a*s+u-a))
def lower (d : GInput p) (r : Risk) (t : Month p) (j : Bucket p) :=
  (j.val:ℝ) * popBound d r t.castSucc / ((p.extraPartitions:ℝ)+1)
def upper (d : GInput p) (r : Risk) (t : Month p) (j : Bucket p) :=
  ((j.val:ℝ)+1) * popBound d r t.castSucc / ((p.extraPartitions:ℝ)+1)
def selectBox (d : GInput p) (x : GPlan p) (r : Risk) (i : Health) (t : Month p) (j : Bucket p) :=
  box (d.alpha*d.beta) (x.population 0 r i t.castSucc) (x.proxy r i t) (x.screening r t)
      (lower d r t j) (upper d r t j)

theorem endpoints (d : GInput p) (r : Risk) (t : Month p) (j : Bucket p)
    (u : 0 ≤ popBound d r t.castSucc) :
    0 ≤ lower d r t j ∧ lower d r t j ≤ upper d r t j ∧ upper d r t j ≤ popBound d r t.castSucc := by
  have n : 0 < (p.extraPartitions:ℝ)+1 := by positivity
  have v : (j.val:ℝ)+1 ≤ (p.extraPartitions:ℝ)+1 := by
    exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)
  unfold lower upper
  refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) u) n.le,?_,?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) u) n.le
  · rw [div_le_iff n,mul_comm (popBound d r t.castSucc)]
    exact mul_le_mul_of_nonneg_right v u

theorem chosen (d : GInput p) (x : Decision p) (r : Risk) (i : Health) (t : Month p) :
    envelope d x r i t (x.partition r i t) ↔ selectBox d x.toPlan r i t (x.partition r i t) := by
  simp only [envelope,selectBox,box,lower,upper,if_true,sub_self,mul_zero,sub_zero,add_zero,mul_one,
     add_sub_cancel,add_sub_cancel_left,mul_sub,mul_add,←mul_assoc]
  <;> constructor <;> intro h <;> repeat' first | constructor | linarith
theorem relax (γ u v s a c U M : ℝ) (g : 0 ≤ γ) (h : 2*γ*U + 1 ≤ M)
    (hu : 0 ≤ u ∧ u ≤ U) (hv : 0 ≤ v ∧ v ≤ γ*U)
    (hs : 0 ≤ s ∧ s ≤ 1) (e : 0 ≤ a ∧ a ≤ c ∧ c ≤ U) :
    γ*a*s-M ≤ v ∧ v ≤ γ*c*s+M ∧ γ*c*s+γ*u-γ*c-M ≤ v ∧ v ≤ γ*a*s+γ*u-γ*a+M := by
  have A := mul_le_mul_of_nonneg_left e.2.1 g
  have C := mul_le_mul_of_nonneg_left e.2.2 g
  have Uc := mul_le_mul_of_nonneg_left hu.2 g
  have ua := mul_nonneg g hu.1
  have na := mul_nonneg g e.1
  have nc := na.trans A
  have sa := mul_le_of_le_one_right na hs.2
  have sc := mul_le_of_le_one_right nc hs.2
  have va := mul_nonneg na hs.1
  have vc := mul_nonneg nc hs.1
  refine ⟨?_,?_,?_,?_⟩ <;> linarith
theorem allBoxes (d : GInput p) (hd : (gold p).accepts d) (x : Decision p)
    (r : Risk) (i : Health) (t : Month p)
    (pu : 0 ≤ x.population 0 r i t.castSucc ∧ x.population 0 r i t.castSucc ≤ popBound d r t.castSucc)
    (pv : 0 ≤ x.proxy r i t) (ps : 0 ≤ x.screening r t ∧ x.screening r t ≤ 1)
    (sel : selectBox d x.toPlan r i t (x.partition r i t)) :
    ∀ b, envelope d x r i t b := by
  intro b
  by_cases a : x.partition r i t = b
  · subst b; exact (chosen d x r i t).mpr sel
  have g := hd.2.2.2.1.le
  have ep := endpoints d r t (x.partition r i t) (pu.1.trans pu.2)
  have up := (mul_le_of_le_one_right (mul_nonneg g (ep.1.trans ep.2.1)) ps.2).trans
    (mul_le_mul_of_nonneg_left ep.2.2 g)
  have q := relax _ _ _ _ _ _ _ _ g (hd.2.2.2.2.2.2.2 r t.castSucc) pu ⟨pv,sel.2.1.2.trans up⟩ ps
    (endpoints d r t b (pu.1.trans pu.2))
  simp only [envelope,a,if_false,mul_zero,add_zero,sub_zero,mul_one]
  exact ⟨pu.1,pu.2,q⟩

theorem sumIn {n : ℕ} (P : Prop) [Decidable P] (f : Fin n → ℝ) :
    (∑ i,if P then f i else 0) = if P then ∑ i,f i else 0 := by
  by_cases h : P <;> simp [h]
theorem living (i : Fin 14) (a : ℝ) :
    (if i.val ≤ 12 then a else 0) = if i.val = 13 then 0 else a := by
  split_ifs <;> first | rfl | omega
theorem notFirst (i : Fin 14) (a : ℝ) :
    (if i.val ≥ 1 then a else 0) = if i.val = 0 then 0 else a := by
  split_ifs <;> first | rfl | omega
theorem calendar (t y : ℕ) : (t ≥ 12*y ∧ t < 12*y+12) ↔ t/12=y := by omega
theorem zeroSite (s : Site) : s.val = 0 ↔ s=0 := ⟨fun h => Fin.ext h,fun h => by subst s;rfl⟩
theorem oneSite (s : Site) : s.val = 1 ↔ s=1 := ⟨fun h => Fin.ext h,fun h => by subst s;rfl⟩
theorem ordered (a b c : ℝ) : a-b+c = a+c-b := by ring
theorem asInt (a : ℕ) : (a:ℝ) ≥ 1 ↔ 1 ≤ a := by exact_mod_cast Iff.rfl


theorem agree (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    (adapted p).feasible d x ↔ ∃ z : Decision p, z.toPlan=x ∧ (gold p).feasible d z := by
  dsimp only [adapted,signed,submitted]
  simp only [notFirst,living,calendar,sumIn,zeroSite,oneSite,asInt,Nat.cast_add,Nat.cast_one,
    neg_div,←sub_eq_add_neg,ordered]
  constructor
  · rintro ⟨init,bounds,lo,hi,newCare,special,share,f0,f1,f2,f3,f4,big,env,budget,staff,load⟩
    have sel (r : Risk) (i : Health) (t : Month p) : ∃ j,selectBox d x r i t j :=
      (env r t i).2.2
    let z : Decision p := ⟨x,fun r i t => Classical.choose (sel r i t)⟩
    refine ⟨z,rfl,fun k s => (staff k s).1,init,fun q r i t => bounds q r t i,
      fun r t => (env r t 0).2.1,?_,budget,fun k s t => load t k s⟩
    intro r t i
    refine ⟨?_,allBoxes d hd z r i t (bounds 0 r t.castSucc i) (env r t i).1 (env r t i).2.1
      (Classical.choose_spec (sel r i t))⟩
    refine ⟨?_,f1 r t i,f2 r t i,?_,f4 r t i,(lo r t i).1,(newCare r t i).1,
      (share r t i).2,(share r t i).1,(env r t i).1,?_,?_⟩
    · simpa only [z,mul_comm] using f0 r t i
    · simpa only [z,mul_assoc] using f3 r t i
    · split
      · next h => exact (lo r t i).2 h
      split
      · next h => exact hi r t i ⟨by omega,by omega⟩
      · have e : i=13 := Fin.ext (show i.val=13 by omega)
        subst i;exact (special r t).1
    · split
      · next e =>
        rcases e with a|a
        · have q : i=0 := Fin.ext a
          subst i;exact (special r t).2.1
        · have q : i=13 := Fin.ext a
          subst i;exact (special r t).2.2
      · exact (newCare r t i).2 ⟨by omega,by omega⟩
  · rintro ⟨z,rfl,staff,init,bounds,screen,rules,budget,load⟩
    have tr r t i := (rules r t i).1
    have calls r t i := (tr r t i).2.2.2.2.2
    refine ⟨init,fun q r t i => bounds q r i t,?_,?_,?_,?_,
      fun r t i => ⟨(calls r t i).2.2.2.1,(calls r t i).2.2.1⟩,?_,
      fun r t i => (tr r t i).2.1,fun r t i => (tr r t i).2.2.1,?_,fun r t i => (tr r t i).2.2.2.2.1,
      hd.2.2.2.2.2.2.2,?_,budget,fun k s => ⟨staff k s,neg_lt_zero.mpr (sign d hd s)⟩,
      fun t k s => load k s t⟩
    · intro r t i
      refine ⟨(calls r t i).1,?_⟩
      intro h
      exact (if_pos h).mp (calls r t i).2.2.2.2.2.1
    · rintro r t i ⟨a,b⟩
      have h := (calls r t i).2.2.2.2.2.1
      rw [if_neg (by omega),if_pos (by omega)] at h
      exact h
    · intro r t i
      refine ⟨(calls r t i).2.1,?_⟩
      rintro ⟨a,b⟩
      have h := (calls r t i).2.2.2.2.2.2
      rw [if_neg (by omega)] at h
      exact h
    · intro r t
      have a := (calls r t 13).2.2.2.2.2.1
      have b := (calls r t 0).2.2.2.2.2.2
      have c := (calls r t 13).2.2.2.2.2.2
      norm_num at a b c
      exact ⟨a,b,c⟩
    · intro r t i
      simpa only [mul_comm] using (tr r t i).1
    · intro r t i
      simpa only [mul_assoc] using (tr r t i).2.2.2.1
    · intro r t i
      exact ⟨(calls r t i).2.2.2.2.1,screen r t,z.partition r i t,
        (chosen d z r i t).mp ((rules r t i).2 (z.partition r i t))⟩

theorem cost (d : GInput p) (x : Decision p) :
    (gold p).value d x = (adapted p).value d x.toPlan := by
  simp only [gold,model,adapted,signed,submitted,Finset.mul_sum]
theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (adapted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨x.toPlan,(agree d hd _).mpr ⟨x,rfl,h⟩,rfl,(cost d x).symm⟩
  · intro d hd x h
    obtain ⟨z,e,f⟩ := (agree d hd x).mp h
    subst x
    exact ⟨z,f,rfl,cost d z⟩
end
#print axioms sign
#print axioms rawConflict
#print axioms allBoxes
#print axioms agree
#print axioms cost
#print axioms fullClaim


#check fullClaim

#check sign
#check rawConflict
#check allBoxes
#check agree
#check cost
#check fullClaim
