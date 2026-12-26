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
namespace Bus
open WholeReference
open scoped BigOperators
variable {p : GParam}
def run (d : GInput p) (f : Nat → ℝ) :=
  Nat.rec (motive:=fun _ => ℝ × ℝ) (d.speed,d.position)
    (fun i a => ((1-2/d.relaxation)*a.1+(2/d.relaxation)*f i,2*a.1+a.2))
def atStep (u : Plan p) (n : Nat) := ∑ t, if t.val=n then u t else 0
def simulate (d : GInput p) (u : Plan p) : Decision p :=
  ⟨u,fun n => (run d (atStep u) n.val).1,fun n => (run d (atStep u) n.val).2⟩
theorem period (u : Plan p) (i : Period p) : atStep u i.val = u i := by
  simp [atStep,← Fin.ext_iff]
theorem propagate (d : GInput p) (u : Plan p) (i : Period p) :
    (simulate d u).speed i.succ =
      (1-2/d.relaxation)*(simulate d u).speed i.castSucc+(2/d.relaxation)*u i ∧
    (simulate d u).position i.succ = (simulate d u).position i.castSucc+2*(simulate d u).speed i.castSucc := by
  change (1-2/d.relaxation)*(simulate d u).speed i.castSucc+(2/d.relaxation)*atStep u i.val = _ ∧
    2*(simulate d u).speed i.castSucc+(simulate d u).position i.castSucc = _
  rw [period,add_comm (2*_)]
  exact ⟨rfl,rfl⟩
theorem unique (d : GInput p) (x : Decision p) (h : (gold p).feasible d x) :
    simulate d x.control = x := by
  have state : ∀ (n : Nat) (hn : n < p.extraSteps+6),
      (simulate d x.control).speed ⟨n,hn⟩ = x.speed ⟨n,hn⟩ ∧
      (simulate d x.control).position ⟨n,hn⟩ = x.position ⟨n,hn⟩ := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨h.1.symm,h.2.1.symm⟩
    | succ n ih =>
      intro hn
      let i : Period p := ⟨n,by omega⟩
      obtain ⟨speed,pos,_⟩ := h.2.2.2.2.2.2 i
      have prev := ih (by omega)
      have sp : (simulate d x.control).speed i.castSucc = x.speed i.castSucc := prev.1
      have po : (simulate d x.control).position i.castSucc = x.position i.castSucc := prev.2
      have rec := propagate d x.control i
      change (simulate d x.control).speed i.succ = x.speed i.succ ∧
        (simulate d x.control).position i.succ = x.position i.succ
      rw [rec.1,rec.2,speed,pos,sp,po]
      exact ⟨rfl,rfl⟩
  have sp : (simulate d x.control).speed = x.speed := funext fun i => (state i.val i.isLt).1
  have po : (simulate d x.control).position = x.position := funext fun i => (state i.val i.isLt).2
  exact congrArg₂ (Decision.mk x.control) sp po

theorem light (L : List (ℝ × ℝ)) (x v c : ℝ) :
    (inside x L → v=c) ↔ ∀ s ∈ L, x ≤ s.1 ∨ x ≥ s.2 ∨ v=c := by
  constructor
  · intro h s hs
    by_cases a : x ≤ s.1
    · exact Or.inl a
    by_cases b : x ≥ s.2
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (h ⟨s,hs,not_le.mp a,not_le.mp b⟩))
  · rintro h ⟨s,hs,a,b⟩
    exact ((h s hs).resolve_left a.not_le).resolve_left b.not_le
theorem law (d : GInput p) (u : Plan p) :
    (gold p).feasible d (simulate d u) ↔ (submitted p).feasible d u := by
  let z := simulate d u
  let last : Period p := Fin.last (p.extraSteps+4)
  constructor
  · rintro ⟨_,_,dist,stop,lo,hi,run⟩
    refine ⟨⟨lo,?_⟩,?_,?_,?_⟩
    · rwa [min_comm]
    · intro t ht
      have eq : t=last := by
        apply Fin.ext
        change t.val+1=p.extraSteps+5 at ht
        change t.val = p.extraSteps+4
        omega
      subst t
      exact ⟨(abs_lt.mp dist).1,(abs_lt.mp dist).2,stop⟩
    · intro t l b
      exact (light _ _ _ _).mp (((run t).2.2 l b).1)
    · intro t l b
      exact (light _ _ _ _).mp (((run t).2.2 l b).2)
  · rintro ⟨⟨lo,hi⟩,endState,jam,free⟩
    have term := endState last rfl
    refine ⟨rfl,rfl,abs_lt.mpr ⟨term.1,term.2.1⟩,term.2.2,lo,?_,?_⟩
    · rw [min_comm]; exact hi
    · intro t
      refine ⟨(propagate d u t).1,(propagate d u t).2,?_⟩
      intro l b
      exact ⟨(light _ _ _ _).mpr (jam t l b),(light _ _ _ _).mpr (free t l b)⟩
theorem coast (d : GInput p) (n : Nat) :
    run d (fun _ => 0) n =
      (speedWithout d.speed d.relaxation n,posWithout d.speed d.position d.relaxation n) := by
  induction n with
  | zero => simp [run,speedWithout,posWithout]
  | succ n ih =>
    change ((1-2/d.relaxation)*(run d (fun _ => 0) n).1+(2/d.relaxation)*0,
      2*(run d (fun _ => 0) n).1+(run d (fun _ => 0) n).2) = _
    rw [ih]
    simp only [speedWithout,posWithout,Finset.sum_range_succ,pow_succ]
    apply Prod.ext <;> dsimp only <;> ring
theorem score (d : GInput p) (u : Plan p) :
    (submitted p).value d u = (gold p).value d (simulate d u) := by
  let e := fun i : Period p => d.reference i - (simulate d u).position i.succ
  let b := fun i : Period p => d.reference i - (run d (fun _ => 0) (i.val+1)).2
  change (∑ i, ((d.track i*((e i-b i)*(e i-b i))+d.inputWeight i*(u i*u i))/2+
    d.track i*b i*(e i-b i))) =
    (∑ i, (d.inputWeight i*(u i)^2+d.track i*(e i^2-(d.reference i-
      posWithout d.speed d.position d.relaxation (i.val+1))^2)))/2
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [b]
  rw [coast]
  dsimp only
  ring
end Bus
open Bus
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x hx
    have e := unique d x hx
    have y : (gold p).feasible d (simulate d x.control) := by rw [e]; exact hx
    have q := score d x.control
    rw [e] at q
    exact ⟨x.control,(law d _).mp y,rfl,q⟩
  · exact fun d _ u hu => ⟨simulate d u,(law d u).mpr hu,rfl,(score d u).symm⟩
end
#print axioms Bus.unique
#print axioms Bus.light
#print axioms Bus.law
#print axioms Bus.coast
#print axioms Bus.score
#print axioms effective

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
#print axioms R13exact
#check R13exact
#check Bus.unique
#check Bus.light
#check Bus.law
#check Bus.coast
#check Bus.score
#check effective
