import Predicates
import PlanGraph
set_option linter.unusedVariables false
set_option maxRecDepth 3600
open WholeReference StorageScore
open scoped BigOperators
noncomputable section

def runSum {p : Nat} (f : Fin p → ℝ) (j : Nat) :=
  ∑ i, if (i.val : ℝ) < (j : ℝ) then f i else 0

theorem runZero {p : Nat} (f : Fin p → ℝ) : runSum f 0 = 0 := by
  simp [runSum, not_lt.mpr (Nat.cast_nonneg (α := ℝ) _)]

theorem runNext {p : Nat} (f : Fin p → ℝ) (t : Fin p) :
    runSum f (t.val + 1) = runSum f t.val + f t := by
  have step (i : Fin p) :
      (if (i.val : ℝ) < (↑(t.val+1) : ℝ) then f i else 0) =
      (if (i.val : ℝ) < (t.val : ℝ) then f i else 0) +
      (if t = i then f i else 0) := by
    simp only [Nat.cast_lt]
    rcases lt_trichotomy i.val t.val with h|h|h
    · have ne : t ≠ i := fun e => h.ne (congrArg Fin.val e.symm)
      simp [h, Nat.lt_succ_of_lt h, ne]
    · have hi := Fin.ext h
      subst i
      simp
    · have ne : t ≠ i := fun e => h.ne (congrArg Fin.val e)
      simp [ne, not_lt.mpr h.le, not_lt.mpr (Nat.succ_le_of_lt h)]
  unfold runSum
  simp_rw [step]
  rw [Finset.sum_add_distrib]
  simp

theorem cumulative (p : Parameter) (d : Input p) (x : Plan p) (dyn : gold3 p d x) :
    sub9 p d x := by
  simp only [sub9, StorageScore.before, StorageScore.firstTime]
  let f := fun i : Fin p => d.chargeFactor*x.charge i-d.generationFactor*x.generate i
  have history (k : Nat) (hk : k < p+1) :
      x.energy ⟨k,hk⟩ = x.energy 0 + runSum f k := by
    induction k with
    | zero => rw [runZero,add_zero]; rfl
    | succ k ih =>
      let t : Fin p := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have prev : x.energy t.castSucc = x.energy 0 + runSum f t.val :=
        ih (Nat.lt_of_succ_lt hk)
      change x.energy t.succ = x.energy 0 + runSum f (t.val+1)
      change ∀ i : Fin p, x.energy i.succ = x.energy i.castSucc +
        d.chargeFactor*x.charge i - d.generationFactor*x.generate i at dyn
      rw [dyn t,prev,runNext]
      dsimp [f]
      ring
  intro t
  exact history t.val (Nat.lt_succ_of_lt t.isLt)

theorem agree (p : Parameter) (d : Input p) (x : Plan p) :
    (WholeReference.model p).feasible d x ↔ (submitted p).feasible d x := by
  change (gradingModel p).feasible d x ↔ actual_constraint p d x
  rw [cover_constraint]
  have binary (b : Bool) :
      (if b = true then (1:ℝ) else 0) = 0 ∨ (if b = true then (1:ℝ) else 0) = 1 := by
    cases b <;> simp
  have dyn : sub10 p d x ↔ gold3 p d x := by
    simp only [sub10,gold3,afterTime,before,← add_sub_assoc]
  have init : sub8 p d x ↔ gold4 p d x := by
    simp only [sub8,gold4,firstTime,ge_iff_le]
  have up : sub11 p d x ↔ gold5 p d x := by simp only [sub11,gold5,before]
  have low : sub12 p d x ↔ gold6 p d x := by simp only [sub12,gold6,before,ge_iff_le]
  have endp : sub13 p d x ↔ gold8 p d x := by
    simp only [sub13,gold8,firstTime]
    exact ⟨fun h ht => (h ht).symm,fun h ht => (h ht).symm⟩
  unfold actual_constraint
  rw [dyn,init,up,low,endp]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
    exact ⟨fun i => binary _,fun i => binary _,h2,fun t => (h7 t).1,fun t => (h7 t).2,
      h0,h1,h4,cumulative p d x h3,h3,h5,h6,h8⟩
  · rintro ⟨_,_,h2,h4,h5,h6,h7,h8,_,h10,h11,h12,h13⟩
    exact ⟨h6,h7,h2,h10,h8,h11,h12,fun t => ⟨h4 t,h5 t⟩,h13⟩

theorem values (p : Parameter) (d : Input p) (x : Plan p) :
    (WholeReference.model p).value d x = (submitted p).value d x := by
  change (gradingModel p).value d x = sub0 p d x
  rw [cover_objective]
  simp only [gold9,sub0,Finset.sum_sub_distrib]

theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := WholeReference.model p)
    (b := submitted p) rfl ?_ ?_
  · intro d _ x h
    exact ⟨x,(agree p d x).mp h,rfl,(values p d x).symm⟩
  · intro d _ x h
    exact ⟨x,(agree p d x).mpr h,rfl,values p d x⟩

#print axioms verified
