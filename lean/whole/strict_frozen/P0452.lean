import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open CompleteCareAction Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000
attribute [local instance] Classical.propDecidable
abbrev sz : Parameter := ⟨1,1,1,fun _ => 0⟩
def emptyS : State sz := ⟨fun _ _ _ _ => 0,fun _ _ => 0⟩
def seen : State sz := ⟨fun t _ _ _ => if t.val = 0 then 1 else 0,fun _ _ => 0⟩
def act (n : ℕ) : Action sz :=
  ⟨fun _ _ => 0,fun _ _ => n,fun _ _ _ => 0,fun _ _ => false,fun _ => false,fun _ => 0,0,0,0⟩
def d : Input sz :=
  ⟨fun _ => 1,fun _ => 2,fun _ _ _ _ => 1,fun _ _ => 0,seen,fun _ => 0,fun _ _ => 1,
   fun _ _ n => if n = 0 then 1 else 0,fun _ _ => 0,0,0,1,0,0,0,0,0,0⟩
def rootz : Pair sz := (emptyS,act 0)
def mass : Weights sz := fun z => if z = rootz then 1 else 0
def dual : Prices sz := ⟨0,fun _ _ _ _ => 0, fun _ _ => 0⟩
def result : Result sz := ⟨mass,dual,act 1⟩
theorem massSum {α : Type} [DecidableEq α] (u : α) : Summable (fun v => if v = u then (1:ℝ) else 0) :=
  summable_of_ne_finset_zero (s:= {u}) (by intro v h; simp at h; simp [h])
theorem valid : (WholeReference.model sz).accepts d := by
  have hh : Summable (fun n : Nat => if n = 0 then (1:ℝ) else 0) := by
    exact summable_of_ne_finset_zero (s:= {(0:Nat)}) (by intro n h; simp at h; simp [h])
  change (model sz).accepts d
  refine ⟨?_,by decide,by decide,one_pos,le_rfl,le_rfl,fun _ _ => le_rfl,⟨0,rfl⟩,?_⟩
  · constructor
    · intro t k l j
      have hj : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
      simp [d,seen,zeroRow,hj]
      split <;> omega
    · intro k l; exact le_rfl
  · intro k
    refine ⟨by simp [d],by simp [d,sz],by simp [d],by simp [d,sz],le_rfl,?_,?_,?_⟩
    · simp [d,J,sz]
    · intro j
      have hj : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
      simp [d,hj]
    · intro l
      refine ⟨by simp [d],fun n => by simp [d]; split <;> norm_num,hh,?_,?_⟩
      · simp [d]
      · exact summable_of_ne_finset_zero (s:= {(0:Nat)}) (by intro n h; simp at h; simp [h,d])
theorem emptyOK : stockOK d emptyS ∧ actOK d emptyS (act 0) := by
  simp [stockOK,emptyS,actOK,d,today,act,bit]
theorem seenOK : actOK d seen (act 1) := by
  simp [seen,actOK,d,today,act,bit,J,sz]
theorem zeroImmediate (a : Action sz) : immediate d a = 0 := by simp [immediate,d]
theorem zeroArrival (k : K sz) (l : L sz) : arrival d k l = 0 := by
  have e (n : Nat) : (n:ℝ)*d.referralMass k l n = 0 := by by_cases h : n=0 <;> simp [d,h]
  simp only [arrival,e,tsum_zero]
theorem xZero (z : Pair sz) (t : T sz) (k : K sz) (l : L sz) (j : J sz k) :
    mass z * dx d z t k l j = 0 := by
  by_cases h : z = rootz
  · simp [h,rootz,dx,emptyS,d]
  · simp [mass,h]
theorem yZero (z : Pair sz) (k : K sz) (l : L sz) :
    mass z * dy d z k l = 0 := by
  by_cases h : z = rootz
  · simp [h,rootz,dy,emptyS,d]
  · simp [mass,h]
theorem feasible : (WholeReference.model sz).feasible d result := by
  change (model sz).feasible d result
  refine ⟨?_,?_,?_,?_,seenOK,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro z
      by_cases h : z = rootz
      · simpa [mass,result,h] using emptyOK
      · simp [mass,result,h]
    · exact summable_of_ne_finset_zero (s:= {rootz}) (by intro z h; simp at h; simp [result,mass,h])
    · simp [zeroImmediate,summable_zero]
    · simp [d,result,mass]
    · intro t k l j
      simp [result,xZero,summable_zero]
      simp [target,d]
    · intro k l
      simp [result,yZero,zeroArrival,summable_zero]
  · intro b _
    simp [calibration,zeroImmediate]
  · simp [pricesOK,result,dual,zeroImmediate]
  · intro v hv
    have base := hv.2.2 emptyS (act 0) emptyOK.1 emptyOK.2
    simp only [dualScore,zeroArrival,mul_zero,Finset.sum_const_zero,add_zero]
    rw [zeroImmediate] at base
    simp [dx,dy,emptyS,d] at base
    simpa [target,result,dual,d] using base
  · intro a _
    simp only [score,zeroImmediate]
    simp [d]
theorem strictDifferent : ¬ ∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro h
  obtain ⟨x,hx,_,_⟩ := ((h sz).2 d valid result _).mp ⟨result,feasible,rfl,rfl⟩
  have he := (hx.2.1 0 0 0 0).2 (Or.inl rfl)
  have hi := hx.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs := ((hx.2.2.1 _).mp hi).1
  have hb := (hs 0 0 0 0).2 he
  exact Nat.one_ne_zero hb
#print axioms strictDifferent
