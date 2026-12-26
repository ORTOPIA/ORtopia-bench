import Submission
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace R20Probe
open WholeReference
open scoped BigOperators
noncomputable section
abbrev p : Parameter := ⟨0,1,1,6⟩
def enc (v : State p) (j : Feature p) :=
  if j.val = 0 then v 0 else if j.val = 1 then v 1 else v 0 * v 1
def samples (t : Fin (p.samples+1)) (j : Coord p) : ℝ :=
  if t.val = j.val+1 ∨ t.val = 3 then 1 else 0
def inverse (n : ℕ) (j : Feature p) : ℝ :=
  if n = 1 then (if j.val = 0 then 1 else if j.val = 2 then -1 else 0)
  else if n = 2 then (if j.val = 1 then 1 else if j.val = 2 then -1 else 0)
  else if n = 3 ∧ j.val = 2 then 1 else 0
def inverseD (t : Obs p) : Channel p → ℝ
  | none => if t.val = 5 then 1 else 0
  | some none => if t.val = 4 then 1 else 0
  | some (some none) => if t.val = 0 then 1 else 0
  | some (some (some j)) => inverse t.val j
def d : Input p where
  measured := fun _ => 0
  reference := fun _ => 0
  leadSpeed := 0
  commandLimit := 0
  encode := enc
  physical := samples
  control := fun t => if t.val = 0 then 1 else 0
  disturbance := fun t => if t.val = 4 then 1 else 0
  attack := fun t => if t.val = 5 then 1 else 0
  pinvD := inverseD
  pinvZ := fun t => inverse (t.val+1)
  liftError := fun _ => 0
  projectionError := fun _ => 0
  enclose := fun _ => ⟨fun _ => 0,1,fun _ _ => 1⟩
  disturbanceRadius := 1
  inputErrorRadius := 1
  gapTolerance := 0
  speedTolerance := 0
  gapWeight := 1
  speedWeight := 1
  inputWeight := 1
  decay := 1

theorem sumFeatures (f : Feature p → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 := by
  change (∑ i : Fin 3, f i) = _
  simp [Fin.sum_univ_succ,add_assoc]

theorem matrixZ : rightPinv (dataZ d) d.pinvZ := by
  constructor
  · change ∀ i j : Fin 3, _ = _
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [dataZ,d,inverse,enc,samples,Obs,p,Fin.sum_univ_succ,Fin.ext_iff]
  · change ∀ i j : Fin 6, _ = _
    intro i j
    simp only [sumFeatures]
    fin_cases i <;> fin_cases j <;>
      norm_num [dataZ,d,inverse,enc,samples,Feature,p,Fin.sum_univ_succ,Fin.ext_iff]

theorem matrixD : rightPinv (dataD d) d.pinvD := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [dataD,d,stack,inverseD,inverse,enc,samples,Obs,p,Fin.sum_univ_succ,Fin.ext_iff]
  · change ∀ i j : Fin 6, _ = _
    intro i j
    simp only [Fintype.sum_option,sumFeatures]
    fin_cases i <;> fin_cases j <;>
      norm_num [dataD,d,stack,inverseD,inverse,enc,samples,Feature,Channel,p,
        Fintype.sum_option,Fin.sum_univ_succ,Fin.ext_iff]

theorem legal : (model p).accepts d := by
  refine ⟨by decide,by decide,by norm_num [d],?_,matrixD,matrixZ,?_,?_⟩
  · intro x i
    fin_cases i <;> rfl
  · intro t
    dsimp [d]; split <;> split <;> norm_num
  · norm_num [d]
def x : Plan p := ⟨fun _ => 0,fun _ _ => 0⟩

theorem zeroLift (i : Feature p) (e a : ℝ) :
    applyModel (dataZ d) (fun _ _ => 0) d.pinvD
      (stack (d.encode d.measured) (commandAt x 0) e a) i = 0 := by
  unfold applyModel
  apply Finset.sum_eq_zero
  rintro (_|(_|(_|j))) _
  · norm_num [dataZ,d,stack,inverseD,enc,samples,Obs,p,Fin.sum_univ_succ]
  · norm_num [dataZ,d,stack,inverseD,enc,samples,Obs,p,Fin.sum_univ_succ]
  · simp [stack,commandAt,x]
  · simp [stack,d,enc]

theorem zeroReach : (fun _ => 0) ∈ reachable d x 1 := by
  rw [reachable]
  refine ⟨_, by rw [reachable]; exact Set.mem_singleton _, 0, 0,
    fun _ _ => 0, fun _ => 0,by norm_num [d],by norm_num [d],
    by norm_num [d], by norm_num [d], ?_⟩
  funext i
  rw [zeroLift,add_zero]

theorem zeroProj : (fun _ => 0) ∈ projected d x 0 := by
  refine ⟨_,zeroReach,fun _ _ => 0,fun _ => 0,by norm_num [d],by norm_num [d],?_⟩
  funext i
  simp [applyModel]

theorem onlyZero {y : State p} (hy : y ∈ projected d x 0) (i : Coord p) : y i = 0 := by
  obtain ⟨z,hz,noise,b,_,hb,rfl⟩ := hy
  have hb0 : b i = 0 := abs_nonpos_iff.mp (hb i)
  have hz0 : z = fun _ => 0 := by
    change z ∈ reachable d x 1 at hz
    rw [reachable] at hz
    obtain ⟨prev,hprev,e,a,err,u,_,_,he,hu,rfl⟩ := hz
    rw [reachable] at hprev
    obtain rfl := Set.mem_singleton_iff.mp hprev
    have he0 : err = fun _ _ => 0 := by
      funext j t; exact abs_nonpos_iff.mp (he j t)
    subst err
    funext j
    have hu0 : u j = 0 := abs_nonpos_iff.mp (hu j)
    rw [zeroLift,hu0,add_zero]
  simp [hz0,applyModel,hb0]

theorem submittedWorks : (submitted p).feasible d x := by
  intro t
  have ht : t = 0 := Subsingleton.elim _ _
  subst t
  refine ⟨by norm_num [d,x],by norm_num [d,x],?_⟩
  intro i
  refine ⟨_,zeroProj,_,zeroProj,?_,?_⟩
  · intro y hy; rw [onlyZero hy];exact ⟨le_rfl,le_rfl⟩
  · simp [checkBox,x,d,tolerance]

theorem coversAll : covers (d.enclose (projected d x 0)) (projected d x 0) := by
  intro y hy
  refine ⟨fun _ => 0,by norm_num,?_⟩
  intro i
  simp [onlyZero hy i,d]

theorem noReference : ¬ ∃ z, (model p).feasible d z := by
  rintro ⟨z,hz⟩
  have hf := ((hz 0).2.2 0).1
  change (0:ℝ) - 0 ≤ 0 - ∑ _ : Fin 1, |(1:ℝ)| at hf
  norm_num [Fin.sum_univ_one] at hf

theorem checked :
    (model p).accepts d ∧ covers (d.enclose (projected d x 0)) (projected d x 0) ∧
    (∃ y, (submitted p).feasible d y) ∧ ¬ (∃ y, (model p).feasible d y) :=
  ⟨legal,coversAll,⟨x,submittedWorks⟩,noReference⟩
#print axioms checked
end
end R20Probe
