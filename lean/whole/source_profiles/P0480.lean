/- A computed zonotope is supplied by a fixed function of plan and step.
   It cannot be selected existentially to pass the box test. Its containment
   is still checked for the entire projected uncertainty set. -/
namespace GeneratedBoxes
open BoxChoice
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 4800
variable {p : Parameter}

structure Profile (p : Parameter) where
  base : Input p
  atStep : Plan p → Step p → Envelope p

def embed (d : Input p) : Profile p :=
  ⟨d,fun x t => d.enclose (projected d x t)⟩
def expanded (p : Parameter) : ModelJudge.Model (Profile p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun u => domain u.base
  feasible := fun u x => ∀ t, allowed u.base.commandLimit (x.command t) ∧
    let b := u.atStep x t
    covers b (projected u.base x t) ∧ ∀ i,
      checkBox u.base x t i (b.center i - radius b i) (b.center i + radius b i)
  observe := fun _ x => x
  value := fun u x => objective u.base x
  sense := .min

theorem restriction (d : Input p) : (expanded p).sense = (model p).sense ∧
    ((expanded p).accepts (embed d) ↔ (model p).accepts d) ∧
    ∀ x v, Reachable (expanded p) (embed d) x v ↔ Reachable (model p) d x v :=
  ⟨rfl,Iff.rfl,fun _ _ => Iff.rfl⟩

/-- Convert a center and the coordinate support radii to a diagonal box. -/
def diagonal (c r : State p) : Envelope p :=
  ⟨c,2*(p.followers+1),fun j i => if j = i then r i else 0⟩

theorem span (c r : State p) (hr : ∀ i, 0 ≤ r i) (i : Coord p) :
    radius (diagonal c r) i = r i := by
  simp [radius,diagonal,apply_ite abs,abs_of_nonneg (hr i)]

theorem coverage (c r : State p) (hr : ∀ i, 0 ≤ r i) (ys : Set (State p)) :
    covers (diagonal c r) ys ↔ ∀ y ∈ ys, ∀ i, |y i - c i| ≤ r i := by
  constructor
  · intro h y hy i
    obtain ⟨a,ha,hc⟩ := h y hy
    have hh := hc i
    simp [diagonal] at hh
    rw [hh,add_sub_cancel_left,abs_mul,abs_of_nonneg (hr i)]
    exact mul_le_of_le_one_left (hr i) (ha i)
  · intro h y hy
    refine ⟨fun j => (y j - c j)/r j,?_,?_⟩
    · intro i
      by_cases e : r i = 0
      · simp [e]
      · rw [abs_div,abs_of_nonneg (hr i),div_le_iff (lt_of_le_of_ne (hr i) (Ne.symm e)),one_mul]
        exact h y hy i
    · intro i
      simp [diagonal]
      by_cases e : r i = 0
      · have a := h y hy i
        rw [e,abs_nonpos_iff] at a
        simp [e,sub_eq_zero.mp a]
      · rw [div_mul_cancel₀ _ e]
        ring

def generated (u : Input p) (c r : Plan p → Step p → State p) : Profile p :=
  ⟨u,fun x t => diagonal (c x t) (r x t)⟩

theorem supportTest (u : Input p) (c r : Plan p → Step p → State p) (x : Plan p)
    (h : ∀ t i, 0 ≤ r x t i) :
    (expanded p).feasible (generated u c r) x ↔ ∀ t, allowed u.commandLimit (x.command t) ∧
      (∀ y ∈ projected u x t, ∀ i, |y i - c x t i| ≤ r x t i) ∧
      ∀ i, checkBox u x t i (c x t i - r x t i) (c x t i + r x t i) := by
  dsimp only [expanded,generated]
  simp only [coverage _ _ (h _),span _ _ (h _)]
  exact Iff.rfl

def demo (m : ℝ) := generated (data m) (fun _ _ => coord 1 0) (fun _ _ => coord 2 0)
theorem feasibleTrial (m : ℝ) : (expanded q).feasible (demo m) trial := by
  unfold demo
  apply (supportTest _ _ _ _ ?_).mpr
  · intro t
    have ht : t = 0 := Subsingleton.elim _ _
    subst t
    refine ⟨by norm_num [allowed,data,trial],?_,?_⟩
    · intro y hy i
      obtain ⟨e,a,he,ha,rfl⟩ := shape m y hy
      have e1 := abs_le.mp he
      have a1 := abs_le.mp ha
      fin_cases i <;> norm_num [coord]
      rw [abs_le]
      constructor <;> linarith
    · intro i
      fin_cases i <;> norm_num [checkBox,tolerance,data,trial,coord]
  · intro _t i
    fin_cases i <;> norm_num [coord]

theorem sharedRecord (m : ℝ) :
    Reachable (expanded q) (demo m) trial 0 ∧ Reachable (submitted q) (data m) trial 0 := by
  refine ⟨⟨_,feasibleTrial m,rfl,?_⟩,⟨_,candidate m,rfl,?_⟩⟩
  · dsimp only [expanded,demo,generated,objective,trial,data]
    norm_num [coord,q,Step,Coord,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · dsimp only [submitted,data,trial]
    norm_num [coord,q,Step,Coord,Fin.sum_univ_succ,Fin.sum_univ_zero]

theorem resolves : (expanded q).accepts (demo 3) ∧
    (expanded q).feasible (demo 3) trial ∧ (submitted q).feasible (data 3) trial ∧
    ¬ (model q).feasible (data 3) trial :=
  ⟨legalData 3,feasibleTrial 3,candidate 3,wide⟩
end
end GeneratedBoxes
#print axioms GeneratedBoxes.restriction
#print axioms GeneratedBoxes.span
#print axioms GeneratedBoxes.coverage
#print axioms GeneratedBoxes.supportTest
#print axioms GeneratedBoxes.feasibleTrial
#print axioms GeneratedBoxes.sharedRecord
#print axioms GeneratedBoxes.resolves
