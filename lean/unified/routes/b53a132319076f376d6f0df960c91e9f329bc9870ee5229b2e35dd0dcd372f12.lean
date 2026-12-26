import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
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
open private WholeReference.bit WholeReference.fills WholeReference.number WholeReference.bounded from WholeReference
open scoped BigOperators
abbrev bit := WholeReference.bit
variable {p : GParam}
theorem bitNat (b : Bool) : bit b = ((if b then 1 else 0 : ℕ) : ℝ) := by
  cases b <;> norm_num [bit,WholeReference.bit]
theorem zeroOne {n : ℕ} {r : ℝ} (h : r = (n : ℝ)) (u : r ≤ 1) : r = 0 ∨ r = 1 := by
  rw [h] at u ⊢
  have v : n ≤ 1 := by exact_mod_cast u
  rcases Nat.eq_zero_or_pos n with a|a
  · left; simp [a]
  · right; simp [show n = 1 by omega]
theorem countBound {n : ℕ} (f : Fin n → Bool)
    (h : (∑ i, bit (f i)) ≤ 1) :
    (∑ i : Fin n, ((i.val : ℝ)+1)*bit (f i)) ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ i : Fin n, (n : ℝ)*bit (f i) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast Nat.succ_le_of_lt i.isLt
      · rw [bitNat]
        exact Nat.cast_nonneg _
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) h
theorem slotBound {n : ℕ} (f : Fin n → ℝ) (nf : ∀ i, 0 ≤ f i)
    (u : ∑ i, f i ≤ (n : ℝ)) (adj : ∀ i j : Fin n, i.val.succ = j.val →
      f j ≤ f i ∧ f i ≤ 1) (i : Fin n) : f i ≤ 1 := by
  by_cases h : i.val.succ < n
  · exact (adj i ⟨i.val.succ,h⟩ rfl).2
  by_cases z : i.val = 0
  · have v : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    exact (Finset.single_le_sum (fun j _ => nf j) (Finset.mem_univ i)).trans (u.trans v)
  have q := adj ⟨i.val-1,by omega⟩ i (by dsimp only;omega)
  exact q.1.trans q.2

theorem dispatch {b t m d : ℝ} (h : b = 0 ∨ b = 1) (nt : 0 ≤ t) (nm : 0 ≤ m) :
    WholeReference.bounded t (d*(1-b)) (m*b) ↔
      ((b = 0 → t = d) ∧ (b = 1 → t ≤ m)) := by
  rcases h with rfl|rfl <;> norm_num [WholeReference.bounded,le_antisymm_iff,nt,neg_nonpos.mpr nm] <;>
    repeat' first | constructor | intro h | linarith
theorem times {b t m d s : ℝ} (h : b = 0 ∨ b = 1) (nt : 0 ≤ t) :
    (d*(1-b)-m*b ≤ t ∧ t ≤ s+m*(1-b) ∧ s-m*(1-b) ≤ t ∧ t ≤ d*(1-b)+m*b) ↔
      ((b = 1 → t = s ∧ t ≤ m) ∧ (b = 0 → t = d ∧ |d-s| ≤ m)) := by
  rcases h with rfl|rfl <;> norm_num [abs_le] <;>
     constructor <;> intro h <;> repeat' first | constructor | linarith
theorem absBound (x y r : ℝ) : WholeReference.bounded x y r ↔ |x - y| ≤ r := by
  rw [abs_le]
  unfold WholeReference.bounded
  constructor <;> intro h <;> constructor <;> linarith
theorem absZero (x r : ℝ) : WholeReference.bounded x 0 r ↔ |x| ≤ r := by
  rw [absBound,sub_zero]

theorem same (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    (submitted p).feasible d x ↔
      (gold p).feasible d x ∧ ∀ b,d.soc b + x.addedSOC b ≤ 100 := by
  dsimp only [gold,model,submitted]
  simp only [WholeReference.number,WholeReference.fills,Nat.cast_succ,absZero]
  let use (h : H p) (k : K p) := ∑ b, bit (x.assigned b h k)
  let jobs (b : B p) := ∑ h, ∑ k, bit (x.assigned b h k)
  have nonnegUse (k : K p) (h : H p) : 0 ≤ use h k := by
    dsimp only [use]
    simp only [bitNat]
    exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have useCases (h : H p) (k : K p) (u : use h k ≤ 1) : use h k = 0 ∨ use h k = 1 := by
    apply zeroOne (n := ∑ b,if x.assigned b h k then 1 else 0) _ u
    simp only [use,bitNat,Nat.cast_sum]
  have jobCases (b : B p) (u : jobs b ≤ 1) : jobs b = 0 ∨ jobs b = 1 := by
    apply zeroOne (n := ∑ h,∑ k,if x.assigned b h k then 1 else 0) _ u
    simp only [jobs,bitNat,Nat.cast_sum]
  constructor
  · rintro ⟨⟨route,bus,nf⟩,one,adj,cnt,hw,sc,index,ifUsed,ifUnused,between,arr,btime,soc,cap,cells,occ,chg,sv,em,defi⟩
    refine ⟨⟨nf,?_,?_,cells⟩,soc⟩
    · intro k
      obtain ⟨⟨lo,hi⟩,nw,ns,ne,nt⟩ := route k
      obtain ⟨q,r,u⟩ := cnt k
      refine ⟨ns,ne,nw,lo,sv k,?_,q.symm,r.symm,u,(hw k).symm,?_,adj k,?_⟩
      · have z := em k
        rw [q] at z
        exact z
      · exact (sc k).trans q.le
      · intro h
        have y := slotBound (fun i => use i k) (nonnegUse k) (q.symm.trans_le hi) (adj k) h
        obtain ⟨a,b,c,e⟩ := (times (useCases h k y) (nt h) (m := d.bigM) (d := d.duration)
          (s := x.headway k * ((h.val:ℝ)+1-1/2))).mpr ⟨ifUsed k h,ifUnused k h⟩
        exact ⟨nt h,a,b,c,e,(index k h).trans q.le⟩
    · intro b
      refine ⟨one b,(bus b).1,(dispatch (jobCases b (one b)) (bus b).1 hd.2.2.2.1.le).mpr (btime b),
        (bus b).2,chg b,occ b,fun h k => ⟨defi b h k,(absBound _ _ _).mpr (between b h k),
        arr b h k,cap b h k,soc b⟩⟩
  · rintro ⟨⟨nf,route,bus,cells⟩,soc⟩
    have upper (k : K p) : x.count k ≤ (p.maxDepartures : ℝ) := by
      obtain ⟨_,_,_,_,_,_,_,r,u,_⟩ := route k
      exact r.symm.trans_le (countBound (fun i => x.countSelected i k) u)
    have time (k : K p) (h : H p) :
        (use h k = 1 → x.tripTime h k = x.headway k * ((h.val:ℝ)+1-1/2) ∧ x.tripTime h k ≤ d.bigM) ∧
        (use h k = 0 → x.tripTime h k = d.duration ∧
          |d.duration-x.headway k*((h.val:ℝ)+1-1/2)| ≤ d.bigM) := by
      obtain ⟨_,_,_,_,_,_,q,_,_,_,_,adj,tm⟩ := route k
      have y := slotBound (fun i => use i k) (nonnegUse k) (q.trans_le (upper k)) adj h
      obtain ⟨nt,a,b,c,e,_⟩ := tm h
      exact (times (useCases h k y) nt).mp ⟨a,b,c,e⟩
    have aux b h k := (bus b).2.2.2.2.2.2 h k
    refine ⟨⟨?_,fun b => ⟨(bus b).2.1,(bus b).2.2.2.1⟩,nf⟩,fun b => (bus b).1,
      ?_,?_,?_,?_,?_,fun k h => (time k h).1,fun k h => (time k h).2,
      fun b h k => (absBound _ _ _).mp (aux b h k).2.1,fun b h k => (aux b h k).2.2.1,
      fun b => (dispatch (jobCases b (bus b).1) (bus b).2.1 hd.2.2.2.1.le).mp (bus b).2.2.1,
      soc,fun b h k => (aux b h k).2.2.2.1,cells,fun b => (bus b).2.2.2.2.2.1,
      fun b => (bus b).2.2.2.2.1,?_,?_,fun b h k => (aux b h k).1⟩
    · intro k
      obtain ⟨a,b,c,e,_,_,_,_,_,_,_,_,tm⟩ := route k
      exact ⟨⟨e,upper k⟩,c,a,b,fun h => (tm h).1⟩
    · intro k
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,adj,_⟩ := route k
      exact adj
    · intro k
      obtain ⟨_,_,_,_,_,_,q,r,u,_⟩ := route k
      exact ⟨q.symm,r.symm,u⟩
    · intro k
      obtain ⟨_,_,_,_,_,_,_,_,_,hw,_⟩ := route k
      exact hw.symm
    · intro k
      obtain ⟨_,_,_,_,_,_,q,_,_,_,sc,_⟩ := route k
      exact sc.trans q.le
    · intro k h
      obtain ⟨_,_,_,_,_,_,q,_,_,_,_,_,tm⟩ := route k
      exact (tm h).2.2.2.2.2.trans q.le
    · intro k
      exact (route k).2.2.2.2.1
    · intro k
      obtain ⟨_,_,_,_,_,em,q,_⟩ := route k
      rw [← q]
      exact em

theorem cost (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold,model,submitted,Finset.mul_sum]

def electric (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with feasible := fun d x => (gold p).feasible d x ∧ ∀ b, d.soc b + x.addedSOC b ≤ 100}
theorem allBuses (p : GParam) : PlanGraph.Equivalent (electric p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨x,(same d hd x).mpr h,rfl,(cost d x).symm⟩
  · intro d hd x h
    exact ⟨x,(same d hd x).mp h,rfl,cost d x⟩

theorem fullClaim (p : GParam) (route : Nonempty (K p)) (slot : Nonempty (H p)) :
    PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    refine ⟨x,(same d hd x).mpr ⟨h,?_⟩,rfl,(cost d x).symm⟩
    intro b
    exact ((h.2.2.1 b).2.2.2.2.2.2 (Classical.choice slot) (Classical.choice route)).2.2.2.2
  · intro d hd x h
    exact ⟨x,((same d hd x).mp h).1,rfl,cost d x⟩
end
#print axioms slotBound
#print axioms times
#print axioms same
#print axioms allBuses
#print axioms fullClaim



#check fullClaim

#check slotBound
#check times
#check same
#check allBuses
#check fullClaim
