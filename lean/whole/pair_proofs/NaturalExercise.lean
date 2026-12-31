import PlanGraph
import Submission
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Tactic.NormNum
namespace NaturalExercise
open WholeReference PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {p : Parameter}
abbrev Date (p : Parameter) := Fin p.nDate
abbrev History {p : Parameter} (i : Date p) := {j : Date p // j ≤ i} → ℝ × ℝ × ℝ
def record (d : Input p) (i : Date p) (w : p.World) : History (p := p) i :=
  fun j => (d.spot w j, d.variance w j, d.shortRate w j)
/-- The event predicate supplied by the data is the pullback of the
observation sigma algebra. The proof works even if the sigma algebra on
the history vectors is not the Borel one. -/
def Natural (d : Input p) : Prop :=
  ∀ i : Date p, ∃ m : MeasurableSpace (History (p := p) i), ∀ A : p.World → Prop,
   d.measurable i A ↔ (MeasurableSpace.comap (record d i) m).MeasurableSet' {w | A w}
theorem common (d : Input p) (natural : Natural d) (i : Date p)
    (A : p.World → Prop) (ha : d.measurable i A)
    (w z : p.World) (hw : ∀ j ≤ i, d.spot w j = d.spot z j ∧
        d.variance w j = d.variance z j ∧ d.shortRate w j = d.shortRate z j) :
    A w ↔ A z := by
  have eq : record d i w = record d i z := by
    funext j
    exact Prod.ext (hw j.val j.property).1
      (Prod.ext (hw j.val j.property).2.1 (hw j.val j.property).2.2)
  obtain ⟨m,hm⟩ := natural i
  obtain ⟨B,_,eb⟩ := (hm A).mp ha
  change w ∈ {w | A w} ↔ z ∈ {w | A w}
  rw [← eb]
  change record d i w ∈ B ↔ record d i z ∈ B
  rw [eq]
theorem constraints (d : Input p) (nat : Natural d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨h,fe,_⟩
    exact ⟨fun w i j a b => h w i j ⟨a,b⟩,fe⟩
  · rintro ⟨h,fe⟩
    exact ⟨fun w i j h' => h w i j h'.1 h'.2,fe,
      fun i w z eq => common d nat i (fun s => x.exercise s i) (fe i) w z eq⟩
theorem objective (d : Input p) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  dsimp only [model,submitted]
  congr 1
  funext w
  refine Finset.sum_congr rfl ?_
  intro i _
  split
  · rw [zero_sub,mul_comm]
  · rfl
theorem full (d : Input p) (nat : Natural d) (y : Plan p) (v : Value p) :
    Reachable (model p) d y v ↔ Reachable (submitted p) d y v := by
  constructor
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints d nat x).mp h,hy,(objective d x).symm.trans hv⟩
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints d nat x).mpr h,hy,(objective d x).trans hv⟩
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ⟨2,Bool,ℝ⟩
  let data : Input q := ⟨1,1,fun _ _ => 1,fun _ _ => 0,fun _ _ => 0,
    fun _ _ => True,fun f => (f true + f false)/2,fun _ _ _ _ => True,fun _ _ _ _ => True⟩
  let x : Plan q := ⟨fun w i => w = true ∧ i.val = 0⟩
  refine PlanGraph.candOnly (a := model q) (b := submitted q) data x ?_ ?_ ?_ (h q)
  · norm_num [model,data,q]
  · refine ⟨?_,fun _ => trivial⟩
    intro w i j hi hj
    exact Fin.ext (hi.2.trans hj.2.symm)
  · rintro ⟨z,hz,hp,_⟩
    change z = x at hp
    subst z
    have bad := (hz.2.2 0 true false (fun _ _ => ⟨rfl,rfl,rfl⟩)).mp ⟨rfl,rfl⟩
    exact Bool.false_ne_true bad.1
end
end NaturalExercise
#print axioms NaturalExercise.common
#print axioms NaturalExercise.constraints
#print axioms NaturalExercise.objective
#print axioms NaturalExercise.full
#print axioms NaturalExercise.separation
