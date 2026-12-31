import Submission
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace SentClinic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}

-- Independently formalized historical statement, SHA-256
-- a6ca3c8705d3f15ff2167c63a1209e01fae42fd72d78c7810d384232dc452531.
-- Line 3: one common appointment table, nonempty equally weighted scenarios,
-- nonnegative integral service and closing times. Lines 5, 7, 9: scenario
-- timing and two binary selectors. Lines 9 and 11: five nonnegative totals.
structure Schedule (p : Parameter) where
  visit : Plan p
  ready : K p → N p → S p → ℝ
  staff : K p → N p → S p → ℝ
  start : K p → N p → S p → ℝ
  close : N p → S p → ℝ
  patientBranch : K p → N p → S p → Nat
  staffBranch : K p → N p → S p → Nat
  wait : K p → S p → ℝ
  leisure : K p → S p → ℝ
  idle : N p → S p → ℝ
  usable : N p → S p → ℝ
  overtime : N p → S p → ℝ

def given (d : Input p) : Prop :=
  0 < p.scenarios ∧ (∀ s k n, ∃ t : Nat, d.duration s k n = t) ∧
  (∀ n, ∃ t : Nat, d.normal n = t) ∧
  (∀ k, 0 ≤ d.leisureRate k ∧ d.leisureRate k ≤ d.waitRate k) ∧
  (∀ n, 0 ≤ d.usableRate n ∧ d.usableRate n ≤ d.idleRate n ∧ 0 ≤ d.overtimeRate n)

-- Line 7: maximum of 1 and every (normal shift, scenario workload) pair.
def margin (d : Input p) : ℝ :=
  sSup {m : ℝ | m = 1 ∨ ∃ n s, m = d.normal n + ∑ k, ∑ j, d.duration s k j}

def branch (m a b y : ℝ) (z : Nat) : Prop :=
  y = max a b ∧
  (z = 1 → y = a ∧ y ≤ b + m) ∧ (z = 0 → y = b ∧ y ≤ a + m)

def complete (d : Input p) (x : Schedule p) (s : S p) (k : K p) (n : N p) :=
  x.start k n s + d.duration s k n

def permitted (d : Input p) (x : Schedule p) : Prop :=
  -- Lines 5 and 7. At the first patient/station the selectors have no effect.
  (∀ s k n, x.patientBranch k n s ≤ 1) ∧
  (∀ s k n, x.staffBranch k n s ≤ 1) ∧
  x.visit.appointment 0 0 = 0 ∧
  (∀ k n, 0 ≤ x.visit.appointment k n ∧ x.visit.appointment k n ≤ d.normal n) ∧
  (∀ n (i j : K p), j.val = i.val + 1 → x.visit.appointment i n ≤ x.visit.appointment j n) ∧
  (∀ k (i j : N p), j.val = i.val + 1 → x.visit.appointment k i ≤ x.visit.appointment k j) ∧
  (∀ s k, x.ready k 0 s = x.visit.appointment k 0) ∧
  (∀ s n, x.staff 0 n s = x.visit.appointment 0 n) ∧
  (∀ s k (n j : N p), n.val = j.val+1 → branch (margin d) (x.visit.appointment k n)
    (complete d x s k j) (x.ready k n s) (x.patientBranch k n s)) ∧
  (∀ s n (k j : K p), k.val = j.val+1 → branch (margin d) (x.visit.appointment k n)
    (complete d x s j n) (x.staff k n s) (x.staffBranch k n s)) ∧
  -- Line 9 explicitly allows late service and does not force earliest closing.
  (∀ s k n, x.ready k n s ≤ x.start k n s ∧ x.staff k n s ≤ x.start k n s) ∧
  (∀ s n, d.normal n ≤ x.close n s) ∧
  (∀ s n, complete d x s (Fin.last _) n ≤ x.close n s) ∧
  (∀ s, (∀ k n, 0 ≤ x.ready k n s ∧ 0 ≤ x.staff k n s ∧ 0 ≤ x.start k n s) ∧
    (∀ n, 0 ≤ x.close n s)) ∧
  (∀ s k, x.wait k s = ∑ n, (x.start k n s - x.ready k n s)) ∧
  (∀ s k, x.leisure k s = ∑ n : N p, ∑ j : N p,
    if n.val = j.val+1 then x.ready k n s - complete d x s k j else 0) ∧
  (∀ s n, x.idle n s = ∑ k, (x.start k n s - x.staff k n s)) ∧
  (∀ s n, x.usable n s = ∑ k : K p, ∑ j : K p,
    if k.val = j.val+1 then x.staff k n s - complete d x s j n else 0) ∧
  (∀ s n, x.overtime n s = x.close n s - d.normal n) ∧
  (∀ s, (∀ k, 0 ≤ x.wait k s ∧ 0 ≤ x.leisure k s) ∧
    (∀ n, 0 ≤ x.idle n s ∧ 0 ≤ x.usable n s ∧ 0 ≤ x.overtime n s))

-- Line 11, including the full equal-weight mean and no minimization over lifts.
def expense (d : Input p) (x : Schedule p) : ℝ :=
  (∑ s, ((∑ k, (d.waitRate k * x.wait k s + d.leisureRate k * x.leisure k s)) +
    ∑ n, (d.idleRate n * x.idle n s + d.usableRate n * x.usable n s +
      d.overtimeRate n * x.overtime n s))) / p.scenarios

def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Schedule p
  accepts := given
  feasible := permitted
  observe := fun _ x => x.visit
  value := expense
  sense := .min

abbrev candGraph (p : Parameter) := submitted p

def pack (d : Input p) (x : Schedule p) : (submitted p).Raw d :=
  (x.visit,(x.ready,x.staff,x.start,x.close),(x.patientBranch,x.staffBranch),
    (x.wait,x.leisure),x.idle,x.usable,x.overtime)

def unpack (d : Input p) (x : (submitted p).Raw d) : Schedule p :=
  ⟨x.1,x.2.1.1,x.2.1.2.1,x.2.1.2.2.1,x.2.1.2.2.2,x.2.2.1.1,x.2.2.1.2,
   x.2.2.2.1.1,x.2.2.2.1.2,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2⟩

theorem recover (d : Input p) (x : Schedule p) : unpack d (pack d x) = x := rfl
theorem project (d : Input p) (x : (submitted p).Raw d) : pack d (unpack d x) = x := rfl
theorem cost (d : Input p) (x : Schedule p) :
    (submitted p).value d (pack d x) = expense d x := rfl

theorem chooseMax (m a b y : ℝ) (z : Nat) (hz : z ≤ 1) :
    (a ≤ y ∧ b ≤ y ∧ (z = 1 → y = a ∧ y ≤ b+m) ∧
      (z = 0 → y = b ∧ y ≤ a+m)) ↔ branch m a b y z := by
  constructor
  · rintro ⟨ha,hb,h1,h0⟩
    refine ⟨le_antisymm ?_ (max_le ha hb),h1,h0⟩
    rcases (show z = 0 ∨ z = 1 by omega) with h|h
    · rw [(h0 h).1]
      exact le_max_right _ _
    · rw [(h1 h).1]
      exact le_max_left _ _
  · rintro ⟨e,h1,h0⟩
    exact ⟨e.symm ▸ le_max_left _ _,e.symm ▸ le_max_right _ _,h1,h0⟩

theorem predTest {m : Nat} (j k : Fin (m+1)) :
    ((j.val : Int) = (k.val : Int) - 1) ↔ k.val = j.val+1 := by omega

theorem initial {m : Nat} (k : Fin (m+1)) :
    (¬ ∃ j : Fin (m+1), k.val = j.val+1) ↔ k = 0 := by
  constructor
  · intro h
    by_contra e
    have a : k.val ≠ 0 := fun he => e (Fin.ext he)
    exact h ⟨⟨k.val-1,by omega⟩,by simp only;omega⟩
  · rintro rfl ⟨j,h⟩
    simp at h

theorem final {m : Nat} (k : Fin (m+1)) :
    (¬ ∃ j : Fin (m+1), j.val = k.val+1) ↔ k = Fin.last m := by
  constructor
  · intro h
    by_contra e
    have a : k.val ≠ m := fun he => e (Fin.ext he)
    exact h ⟨⟨k.val+1,by omega⟩,rfl⟩
  · rintro rfl ⟨j,h⟩
    simp only [Fin.val_last] at h
    omega

theorem constraints (d : Input p) (x : Schedule p) :
    (submitted p).feasible d (pack d x) ↔ permitted d x := by
  simp only [submitted,pack,ge_iff_le,Nat.zero_le,true_and,predTest,initial,final]
  constructor
  · rintro ⟨z,y,a,window,po,so,r,v,rx,vx,start,regular,last,nn,wt,lt,it,ut,ot,nonneg⟩
    refine ⟨z,y,a 0 0 ⟨rfl,rfl⟩,window,po,so,fun s k => r s k 0 rfl,
      fun s n => v s n 0 rfl,?_,?_,start,regular,fun s n => last s n _ rfl,nn,wt,lt,it,ut,ot,nonneg⟩
    · intro s k n j he
      exact (chooseMax _ _ _ _ _ (z s k n)).mp (rx s k n j he)
    · intro s n k j he
      exact (chooseMax _ _ _ _ _ (y s k n)).mp (vx s n k j he)
  · rintro ⟨z,y,a,window,po,so,r,v,rx,vx,start,regular,last,nn,wt,lt,it,ut,ot,nonneg⟩
    refine ⟨z,y,?_,window,po,so,?_,?_,?_,?_,start,regular,?_,nn,wt,lt,it,ut,ot,nonneg⟩
    · rintro k n ⟨rfl,rfl⟩
      exact a
    · rintro s k n rfl
      exact r s k
    · rintro s n k rfl
      exact v s n
    · intro s k n j he
      exact (chooseMax _ _ _ _ _ (z s k n)).mpr (rx s k n j he)
    · intro s n k j he
      exact (chooseMax _ _ _ _ _ (y s k n)).mpr (vx s n k j he)
    · rintro s n k rfl
      exact last s n

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨pack d x,(constraints d x).mpr hx,rfl,cost d x⟩
  · intro d ok x hx
    exact ⟨unpack d x,(constraints d _).mp hx,rfl,(cost d _).symm⟩

-- The newer benchmark makes both times deterministic. The old task legally
-- assigns the same appointment table two different closing times and costs.
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  let p : Parameter := ⟨0,0,1⟩
  let d : Input p := ⟨fun _ _ _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
    fun _ => 0,fun _ => 0,fun _ => 1⟩
  let mk : ℝ → Schedule p := fun t => ⟨⟨fun _ _ => 0⟩,fun _ _ _ => 0,fun _ _ _ => 0,
    fun _ _ _ => 0,fun _ _ => t,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ => 0,fun _ _ => 0,
    fun _ _ => 0,fun _ _ => 0,fun _ _ => t⟩
  have ok : (model p).accepts d := by norm_num [model,p,d]
  have go (t : ℝ) (ht : 0 ≤ t) : Reachable (model p) d (mk t).visit (expense d (mk t)) := by
    apply ((h p).2 d ok _ _).mpr
    refine ⟨pack d (mk t),(constraints d _).mpr ?_,rfl,rfl⟩
    norm_num [permitted,complete,p,d,mk,K,N,S,Fin.forall_fin_succ,
      Fin.sum_univ_succ,Fin.sum_univ_zero,ht]
  obtain ⟨a,_,ha,va⟩ := go 0 le_rfl
  obtain ⟨b,_,hb,vb⟩ := go 1 zero_le_one
  have e : a = b := ha.trans hb.symm
  have clash := va.symm.trans ((congrArg ((model p).value d) e).trans vb)
  norm_num [expense,mk,d,p,K,N,S,Fin.sum_univ_succ,Fin.sum_univ_zero] at clash
end
end SentClinic
#print axioms SentClinic.recover
#print axioms SentClinic.project
#print axioms SentClinic.cost
#print axioms SentClinic.chooseMax
#print axioms SentClinic.constraints
#print axioms SentClinic.operational
#print axioms SentClinic.separation
