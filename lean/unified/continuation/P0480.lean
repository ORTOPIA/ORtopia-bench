import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 9000000

private abbrev p : Parameter := ⟨0,1,1,6⟩
private def lift (s : State p) : Lift p := fun i =>
  if i.val = 0 then s 0 else if i.val = 1 then s 1 else s 0 * s 1
private def physical (t : Fin (p.samples+1)) : State p := fun i =>
  if t.val = 3 ∨ t.val = i.val + 1 then 1 else 0

-- Three state coordinates of the lifted observations form a triangular block.
private def invert (k : Nat) (j : Feature p) : ℝ :=
  if k = 1 then (if j.val = 0 then 1 else if j.val = 2 then -1 else 0)
  else if k = 2 then (if j.val = 1 then 1 else if j.val = 2 then -1 else 0)
  else if k = 3 ∧ j.val = 2 then 1 else 0

private def pD (k : Obs p) (j : Channel p) : ℝ := match j with
  | none => if k.val = 5 then 1 else 0
  | some none => if k.val = 4 then 1 else 0
  | some (some none) => if k.val = 0 then 1 else 0
  | some (some (some i)) => invert k.val i
private def pZ (k : Obs p) (j : Feature p) : ℝ := invert (k.val+1) j
private def d : Input p := ⟨fun _ => 0,fun _ => 0,0,0,lift,physical,
 fun k => if k.val = 0 then 1 else 0,fun k => if k.val = 4 then 1 else 0,fun k => if k.val = 5 then 1 else 0,
 pD,pZ,fun _ => 0,fun _ => 0,fun _ => ⟨fun _ => 0,0,fun _ _ => 0⟩,1,1,0,0,1,1,1,1⟩
private def x : Plan p := ⟨fun _ => 0,fun _ _ => 0⟩

private lemma s6 (f : Obs p → ℝ) : (∑ k,f k) =
    f ⟨0,by decide⟩ + (f ⟨1,by decide⟩ + (f ⟨2,by decide⟩ + (f ⟨3,by decide⟩ + (f ⟨4,by decide⟩ + f ⟨5,by decide⟩)))) := by
  change (∑ k : Fin 6, f k) = _
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_three]
  rw [add_assoc]
  rfl
private lemma s3 (f : Feature p → ℝ) : (∑ k,f k) = f 0 + f 1 + f 2 := Fin.sum_univ_three f
private lemma sC (f : Channel p → ℝ) : (∑ k,f k) =
    f none + (f (some none) + (f (some (some none)) +
      (f (some (some (some 0))) + f (some (some (some 1))) + f (some (some (some 2)))))) := by
  rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_option,s3]

private lemma dOk : rightPinv (dataD d) d.pinvD := by
  constructor
  · intro i j
    rcases i with _|(_|(_|i)) <;> rcases j with _|(_|(_|j))
    all_goals try fin_cases i
    all_goals try fin_cases j
    all_goals simp only [s6]
    all_goals simp (config := {decide := true}) [d,dataD,pD,invert,physical,stack,lift]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [sC] <;>
      simp (config := {decide := true}) [d,dataD,pD,invert,physical,stack,lift]

private lemma zOk : rightPinv (dataZ d) d.pinvZ := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [s6] <;>
      simp (config := {decide := true}) [d,dataZ,pZ,invert,physical,lift]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [s3] <;>
      simp (config := {decide := true}) [d,dataZ,pZ,invert,physical,lift]

private lemma hd : (model p).accepts d := by
  change domain d
  refine ⟨by decide,by decide,le_rfl,?_,dOk,zOk,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z i
    fin_cases i <;> rfl
  · intro t
    norm_num [d]
    split_ifs <;> norm_num
  all_goals norm_num [d]

private lemma absZ {a : ℝ} (h : |a| ≤ 0) : a = 0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

private lemma reachZ (z : Lift p) (hz : z ∈ reachable d x 1) : z = fun _ => 0 := by
  rw [reachable] at hz
  obtain ⟨v,hv,e,a,n,b,_,_,hn,hb,rfl⟩ := hz
  rw [reachable] at hv
  change v = d.encode d.measured at hv
  subst v
  have hN : n = fun _ _ => 0 := by funext i k; exact absZ (hn i k)
  have hB : b = fun _ => 0 := by funext i; exact absZ (hb i)
  subst n b
  funext i
  simp only [applyModel,sC,s6]
  norm_num [d,x,dataZ,pD,commandAt,invert,physical,stack,lift]

private lemma projZ (y : State p) (hy : y ∈ projected d x 0) : y = fun _ => 0 := by
  obtain ⟨z,hz,n,b,hn,hb,rfl⟩ := hy
  rw [reachZ z hz]
  have hB : b = fun _ => 0 := by funext i; exact absZ (hb i)
  subst b
  simp [applyModel]

private lemma hx : (model p).feasible d x := by
  intro t
  rw [show t = 0 from Subsingleton.elim _ _]
  refine ⟨⟨by norm_num [d,x],le_rfl⟩,?_,?_⟩
  · intro y hy
    subst_vars
    rw [projZ y hy]
    refine ⟨fun _ => 0,?_,?_⟩ <;> norm_num [d]
  · intro i
    have hr : radius (d.enclose (projected d x 0)) i = 0 :=
      Finset.sum_eq_zero fun k _ => Fin.elim0 k
    simp only [checkBox,hr]
    norm_num [tolerance,d,x]
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨⟨y,⟨u,v⟩,r⟩,hy,eq,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change y = x at eq
  subst y
  have ini := hy.2.2.2.2.1
  have lo := (hy.2.2.2.2.2.2.2.2.1 0 0).1
  have eqlo := (hy.2.2.2.2.2.2.2.1 0 0).1
  rw [eqlo] at lo
  norm_num [s3,d,x,lift,p] at ini lo
  rw [ini] at lo
  norm_num at lo
#print axioms verified
end
