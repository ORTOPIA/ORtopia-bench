import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Option
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace BoxChoice
noncomputable section
set_option maxHeartbeats 8500000
set_option maxRecDepth 5000
abbrev q : Parameter := ⟨0,1,1,6⟩
def coord (g s : ℝ) : State q := fun i => if i.val = 0 then g else s
def lift (y : State q) : Lift q := fun j => if j.val = 0 then y 0 else if j.val = 1 then y 1 else 1
def phys (t : Fin 7) := coord (if t.val = 1 then 1 else 0) (if t.val = 2 then 1 else 0)
def invD (k : Obs q) (i : Channel q) : ℝ :=
  let a : Nat := Option.elim i 5 (fun j => Option.elim j 4 (fun h => Option.elim h 3
    (fun j => if j.val = 2 then 0 else j.val+1)))
  if k.val = 0 then (if a = 0 then 1 else -1) else if k.val = a then 1 else 0
def invZ (k : Obs q) (i : Feature q) : ℝ :=
  if k.val < 2 then (if k.val = i.val then 1 else 0) else if i.val = 2 then 1/4 else -1/4
def box (m : ℝ) : Envelope q := ⟨coord 1 0,1,fun _ => coord m 0⟩
def data (m : ℝ) : Input q :=
  ⟨coord 0 0,coord 1 0,0,1,lift,phys,fun t => if t.val = 3 then 1 else 0,
  fun t => if t.val = 4 then 1 else 0,fun t => if t.val = 5 then 1 else 0,
  invD,invZ,fun _ => 0,fun _ => 0,fun _ => box m,1,1,2,1,1,1,1,1⟩
def trial : Plan q := ⟨fun _ => 0,fun _ => coord 1 0⟩
theorem sum2 (u : Coord q → ℝ) : (∑ i, u i) = u 0 + u 1 := by
  change (∑ i : Fin 2, u i) = _
  rw [Fin.sum_univ_two]
theorem f3 (u : Feature q → Prop) : (∀ i, u i) ↔ u 0 ∧ u 1 ∧ u 2 := by
  constructor
  · intro h; exact ⟨h _,h _,h _⟩
  · intro h i; fin_cases i; exact h.1; exact h.2.1; exact h.2.2
theorem f2 (u : Coord q → Prop) : (∀ i, u i) ↔ u 0 ∧ u 1 := by
  constructor
  · intro h; exact ⟨h _,h _⟩
  · intro h i; fin_cases i; exact h.1; exact h.2
theorem sum3 (u : Feature q → ℝ) : (∑ i, u i) = u 0 + (u 1 + u 2) := by
  change (∑ i : Fin 3, u i) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  rfl
theorem legalData (m : ℝ) : (model q).accepts (data m) := by
  change domain (data m)
  norm_num [domain,rightPinv,dataD,dataZ,data,invD,invZ,stack,lift,phys,coord,sum3,f3,f2,Channel,Obs,q,
    Option.forall,Option.elim,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,sum2,Fintype.sum_option,show (0 : Feature q) ≠ 2 by decide,show (1 : Feature q) ≠ 2 by decide,show (2 : Feature q) ≠ 0 by decide,show (2 : Feature q) ≠ 1 by decide,
    Fin.val_succ,Fin.val_zero,Fin.coe_castSucc]
theorem shape (m : ℝ) (y : State q) (hy : y ∈ projected (data m) trial 0) :
    ∃ e a : ℝ, |e| ≤ 1 ∧ |a| ≤ 1 ∧ y = coord (1-e-a) 0 := by
  obtain ⟨z,hz,n,b,hn,hb,rfl⟩ := hy
  change z ∈ reachable (data m) trial (0+1) at hz
  rw [reachable] at hz
  obtain ⟨z0,h0,e,a,f,g,he,ha,hf,hg,rfl⟩ := hz
  rw [reachable] at h0
  change z0 = lift (coord 0 0) at h0
  subst z0
  simp only [data,sub_zero,abs_nonpos_iff] at hn hb hf hg he ha
  refine ⟨e,a,he,ha,?_⟩
  funext i
  fin_cases i <;> norm_num [hn,hb,hf,hg,trial,commandAt,applyModel,dataD,dataZ,data,invD,invZ,stack,lift,phys,coord,sum3,f3,f2,Channel,Obs,q,
    Option.forall,Option.elim,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,sum2,Fintype.sum_option,show (0 : Feature q) ≠ 2 by decide,show (1 : Feature q) ≠ 2 by decide,show (2 : Feature q) ≠ 0 by decide,show (2 : Feature q) ≠ 1 by decide,
    Fin.val_succ,Fin.val_zero,Fin.coe_castSucc]
  ring
theorem coversBox (m : ℝ) (hm : 2 ≤ m) : covers (box m) (projected (data m) trial 0) := by
  intro y hy
  obtain ⟨e,a,he,ha,rfl⟩ := shape m y hy
  have h : 0 < m := by linarith
  refine ⟨fun _ => (-e-a)/m,fun _ => ?_,?_⟩
  · rw [abs_div,abs_of_pos h,div_le_iff h]
    have h1 := abs_le.mp he
    have h2 := abs_le.mp ha
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro i
    dsimp only [box]
    fin_cases i <;> norm_num [box,coord,q,Fin.sum_univ_succ,Fin.sum_univ_zero,div_mul_cancel₀ _ h.ne']
    ring
theorem tight : (model q).feasible (data 2) trial := by
  intro t
  have ht : t = 0 := Subsingleton.elim _ _
  subst t
  refine ⟨by norm_num [allowed,data,trial],coversBox 2 le_rfl,?_⟩
  intro i
  dsimp only [data,box,radius,checkBox,tolerance]
  fin_cases i <;> norm_num [checkBox,radius,tolerance,data,box,trial,coord,q,Fin.sum_univ_succ,Fin.sum_univ_zero]
theorem wide : ¬ (model q).feasible (data 3) trial := by
  intro ht
  have h := ((ht 0).2.2 0).1
  dsimp only [data,box,radius,tolerance] at h
  norm_num [radius,tolerance,data,box,trial,coord,q,Fin.sum_univ_succ,Fin.sum_univ_zero] at h

def rad (n : Nat) (w : Lift q) := if n = 0 then (0:ℝ) else |w 0|+|w 0|
theorem candidate (m : ℝ) : (submitted q).feasible (data m) trial := by
  refine ⟨by intro t; norm_num [trial,data],⟨(fun n => if n = 0 then lift (coord 0 0) else lift (coord 1 0)),
    rad,rfl,fun w => rfl,?_⟩,⟨0,0,rfl,rfl⟩⟩
  intro t
  have ht : t = 0 := Subsingleton.elim _ _
  subst t
  norm_num [rad,trial,Step,applyModel,dataD,dataZ,data,invD,invZ,stack,lift,phys,coord,sum3,f3,f2,Channel,Obs,q,
    Option.forall,Option.elim,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,sum2,Fintype.sum_option,show (0 : Feature q) ≠ 2 by decide,show (1 : Feature q) ≠ 2 by decide,show (2 : Feature q) ≠ 0 by decide,show (2 : Feature q) ≠ 1 by decide,
    Fin.val_succ,Fin.val_zero,Fin.coe_castSucc]
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a:=model q) (b:=submitted q) (data 3) trial (legalData _) (candidate _) ?_ (h q)
  rintro ⟨y,hy,hp,_⟩
  change y = trial at hp
  subst y
  exact wide hy
theorem wideValid : covers ((data 3).enclose (projected (data 3) trial 0)) (projected (data 3) trial 0) :=
  coversBox _ (by norm_num)
end
end BoxChoice
#print axioms BoxChoice.legalData
#print axioms BoxChoice.shape
#print axioms BoxChoice.coversBox
#print axioms BoxChoice.tight
#print axioms BoxChoice.wideValid
#print axioms BoxChoice.wide
#print axioms BoxChoice.candidate
#print axioms BoxChoice.separation
