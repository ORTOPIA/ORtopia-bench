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
def physical (d : GInput p) : Prop :=
  ∀ v,0 ≤ d.minBattery v ∧
    ∀ i,d.chargeable i = false → min (d.onboardPower v) (d.nodePower i) = 0
def ok (d : GInput p) (x : GPlan p) :=
  ∀ v i j,(x v).arc i j = true → d.allowed i j = true
theorem nz (b : Bool) : 0 ≤ bit b := by cases b <;> norm_num [bit]
theorem eqN (a b : ℕ) : a = b ↔ (a:ℝ) = (b:ℝ) := Nat.cast_inj.symm
theorem leN (a b : ℕ) : a ≤ b ↔ (a:ℝ) ≤ (b:ℝ) := Nat.cast_le.symm
theorem border (s : Finset (Node p)) (x : Route p) :
    (∑ i,∑ j,if i ∈ s ∧ ¬j ∈ s ∧ x.arc i j then (1:ℝ) else 0) =
      ∑ i ∈ s, ∑ j,if j ∉ s then bit (x.arc i j) else 0 := by
  have eq : (∑ i,if i ∈ s then (∑ j,if j ∉ s then bit (x.arc i j) else 0) else 0) =
      ∑ i ∈ s, ∑ j,if j ∉ s then bit (x.arc i j) else 0 := by
    rw [← Finset.sum_filter,show Finset.univ.filter (fun i => i ∈ s) = s by ext; simp]
  rw [← eq]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : i ∈ s
  · rw [if_pos e]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j ∈ s <;> simp [e,h,bit]
  · simp [e]
theorem plug (d : GInput p) (hd : (gold p).accepts d) (ph : physical d) (v : Vehicle p)
    (i : Node p) : 0 < min (d.onboardPower v) (d.nodePower i) ↔ d.chargeable i = true := by
  refine ⟨?_,hd.2.2.2.2.2.2 v i⟩
  intro h
  by_contra f
  exact h.ne ((ph v).2 i (Bool.eq_false_iff.mpr f)).symm

theorem active {b : Bool} (f : ℝ) : (if b then f else 0) = bit b * f := by
  cases b <;> simp [bit]
theorem fromGold (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) : ok d x := by
  intro v i j e
  have t := ((h.1 v).2.2.2.2.1 i j).2
  rw [if_pos e] at t
  exact t.1
theorem fromSub (d : GInput p) (x : GPlan p) (h : (submitted p).feasible d x) : ok d x := by
  intro v i j e
  by_contra n
  exact (((h.1 v i).2.2 j).2 n).1 e

theorem same (d : GInput p) (hd : (gold p).accepts d) (ph : physical d)
    (x : GPlan p) (oa : ok d x) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  have clean v i j : d.allowed i j = true ∧ (x v).arc i j = true ↔ (x v).arc i j = true :=
    ⟨And.right,fun e => ⟨oa v i j e,e⟩⟩
  have out v i : (∑ j, if (x v).arc i j then (1:ℝ) else 0) = outflow (x v) i := rfl
  have inp v j : (∑ i, if (x v).arc i j then (1:ℝ) else 0) = inflow (x v) j := rfl
  have tt v i j : (if (x v).arc i j then d.service i + d.travelTime (d.period ((x v).time i)) i j else 0)
      = bit ((x v).arc i j) * (d.service i + d.travelTime (d.period ((x v).time i)) i j) := active _
  have en v i j : (if (x v).arc i j then d.expectedEnergy (d.period ((x v).time i)) i j else 0)
      = bit ((x v).arc i j) * d.expectedEnergy (d.period ((x v).time i)) i j := active _
  have ct v i : (if min (d.onboardPower v) (d.nodePower i) > 0 then
        (x v).energy i / min (d.onboardPower v) (d.nodePower i) else 0)
        = chargeTime d v (x v) i := by
    simp only [gt_iff_lt,plug d hd ph,chargeTime]
  have other v i :
      (∑ m, if m ≠ terminal p ∧ m ≠ i then
        chargeTime d v (x v) m + d.setup * bit ((x v).charge m) else 0) =
      ∑ m, if m ≠ i ∧ m ≠ terminal p then
        d.setup * bit ((x v).charge m) + chargeTime d v (x v) m else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [and_comm,add_comm]
  have otherE v i :
      (∑ m, if m ≠ terminal p ∧ m ≠ i then (x v).energy m else 0) =
      ∑ m, if m ≠ i ∧ m ≠ terminal p then (x v).energy m else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [and_comm]
  have mark v i : (if (x v).charge i then (1:ℝ) else 0) = bit ((x v).charge i) := rfl
  dsimp only [gold,model,submitted]
  simp only [show Fin.last (p.visits+1) = terminal p from rfl,
    show (0:Fin (p.visits+2)) = depot p from rfl,ge_iff_le,eqN,leN,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,clean,div_one,
    out,inp,border,tt,en,ct,mark,other,otherE]
  constructor
  · rintro ⟨path,all⟩
    have node v i := (path v).2.2.2.1 i
    have charge v i := (node v i).2.2.2.2.2.2
    have edge v i j := (path v).2.2.2.2.1 i j
    have used v i j (q : (x v).arc i j = true) := (if_pos q).mp (edge v i j).2
    have ready v i (q : i ≠ terminal p ∧ min (d.onboardPower v) (d.nodePower i) > 0) :=
      (if_pos (And.intro ((plug d hd ph v i).mp q.2) q.1)).mp (charge v i).2.2
    refine ⟨?_,fun i h => all i h.2,fun v => ⟨(path v).1,(path v).2.1⟩,?_,?_,?_,?_,?_,?_,?_,?_,
      fun v i q => (ready v i q).1,fun v i q => (ready v i q).2.1,fun v i q => (ready v i q).2.2,?_⟩
    · intro v i
      refine ⟨(charge v i).1,?_,fun j => ⟨(edge v i j).1,?_⟩⟩
      · intro e
        have q := (if_neg (fun a => a.2 e)).mp (charge v i).2.2
        exact ⟨Bool.eq_false_iff.mp q.2,q.1⟩
      · intro no
        have n := mt (oa v i j) no
        exact ⟨n,(if_neg n).mp (edge v i j).2⟩
    · intro v i q
      have h := (path v).2.2.1 i q.2 q.1
      exact ⟨h.1.symm,h.1.trans_le h.2⟩
    · rintro v s j ⟨inter,mem⟩
      exact (path v).2.2.2.2.2.2.2.2.2.2.2.2 s
        (fun e => (inter _ e).2 rfl) (fun e => (inter _ e).1 rfl) j mem
    · intro v i
      obtain ⟨l,u,a,b,c,e,_⟩ := node v i
      exact ⟨e,(ph v).1.trans l,c,a,b,l,u⟩
    · intro v
      obtain ⟨t,b,s,e,l,_⟩ := (path v).2.2.2.2.2
      exact ⟨t,b,e,s,l⟩
    · intro v q
      obtain ⟨t,b,_,s⟩ := (path v).2.2.2.2.2.2.2.2.2.2.2.1 q
      obtain ⟨_,_,_,r,a,_⟩ := used v _ _ q
      exact ⟨t.symm,b.symm,r.trans (by rw [(hd.2.2.2.2.1 _).2.1,add_zero]),
        a.trans (by rw [(hd.2.2.2.2.2.1 _ hd.1).2,add_zero]),s⟩
    · intro v i n
      constructor
      · intro e
        by_cases z : i = depot p
        · subst i; exact (path v).1
        have h := (path v).2.2.1 i z n
        exact le_antisymm (h.1.trans_le h.2) (by simpa [bit,e] using (charge v i).2.1)
      · intro e
        have u : ¬(d.chargeable i = true ∧ i ≠ terminal p) :=
          fun a => ((plug d hd ph v i).mpr a.1).ne e.symm
        have q := (if_neg u).mp (charge v i).2.2
        exact ⟨Bool.eq_false_iff.mp q.2,q.1⟩
    · exact fun v i j h => (if_neg h.2).mp (edge v i j).2
    · intro v i j e
      obtain ⟨_,a,b,c,f,g⟩ := used v i j e
      exact ⟨a,g,b,c,f⟩
    · exact fun v => (path v).2.2.2.2.2.2.2.2.2.2.1
  · rintro ⟨dom,all,ends,flow,cut,bounds,start,empty,plugged,off,step,ctm,cb,ce,finish⟩
    refine ⟨?_,?_⟩
    · intro v
      obtain ⟨t,b,e,s,l⟩ := start v
      refine ⟨(ends v).1,(ends v).2,?_,?_,?_,t,b,s,e,l,finish v,?_,?_⟩
      · intro i z n
        have q := flow v i ⟨n,z⟩
        exact ⟨q.1.symm,q.1.trans_le q.2⟩
      · intro i
        obtain ⟨a,_,r,y,u,lo,hi⟩ := bounds v i
        refine ⟨lo,hi,y,u,r,a,(dom v i).1,?_,?_⟩
        · cases f : (x v).charge i with
          | false => exact Finset.sum_nonneg (fun j _ => nz _)
          | true =>
            have q : i ≠ terminal p := fun eq => ((dom v i).2.1 eq).1 f
            exact ((plugged v i q).1 f).symm.le
        · split
          · next q =>
            have h := And.intro q.2 ((plug d hd ph v i).mpr q.1)
            exact ⟨ctm v i h,cb v i h,ce v i h⟩
          · next q =>
            by_cases n : i = terminal p
            · exact ⟨((dom v i).2.1 n).2,Bool.eq_false_iff.mpr ((dom v i).2.1 n).1⟩
            have z := (ph v).2 i (Bool.eq_false_iff.mpr (fun a => q ⟨a,n⟩))
            have h := (plugged v i n).2 z
            exact ⟨h.2,Bool.eq_false_iff.mpr h.1⟩
      · intro i j
        refine ⟨((dom v i).2.2 j).1,?_⟩
        split
        · next h =>
          obtain ⟨a,g,b,c,f⟩ := step v i j h
          exact ⟨oa v i j h,a,b,c,f,g⟩
        · next h =>
          by_cases y : d.allowed i j = true
          · exact off v i j ⟨y,h⟩
          · exact (((dom v i).2.2 j).2 y).2
      · intro h
        obtain ⟨f,g,_,_,spent⟩ := empty v h
        have r := (step v (depot p) (terminal p) h).2.2.1
        exact ⟨f.symm,g.symm,by linarith! only [g,spent,r],spent⟩
      · intro S no ne i hi
        exact cut v S i ⟨fun j e => ⟨fun q => ne (q ▸ e),fun q => no (q ▸ e)⟩,hi⟩
    · intro i e
      exact all i ⟨⟨fun q => by subst i; exact Bool.noConfusion (hd.2.1.symm.trans e),
        fun q => by subst i; exact Bool.noConfusion (hd.1.symm.trans e)⟩,e⟩

theorem cost (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) :
    (gold p).value d x = (submitted p).value d x := by
  dsimp only [gold,model,submitted]
  apply Finset.sum_congr rfl
  intro v _
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  · next q =>
    have e : j = terminal p := not_not.mp q
    subst j
    have z := ((h.1 v).2.2.2.1 (terminal p)).2.2.2.2.2.2.2.2
    rw [if_neg (fun a => a.2 rfl)] at z
    exact z.1

def scope (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with accepts := fun d => (gold p).accepts d ∧ physical d}
theorem fullClaim (p : GParam) : PlanGraph.Equivalent (scope p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨x,(same d hd.1 hd.2 x (fromGold d x h)).mp h,rfl,(cost d x h).symm⟩
  · intro d hd x h
    have q := (same d hd.1 hd.2 x (fromSub d x h)).mpr h
    exact ⟨x,q,rfl,cost d x q⟩
end
#print axioms border
#print axioms same
#print axioms cost
#print axioms fullClaim


#check fullClaim

#check border
#check same
#check cost
#check fullClaim
