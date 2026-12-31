import Parameterized
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
noncomputable section
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 4500000

namespace Warmup
open TransitReplay ModelJudge
abbrev P : Parameter := ⟨fun _ => 1⟩
def D : Input P where
 stations := []
 location := fun _ => ⟨0,false⟩
 trains := []
 cars := [(0,⟨0,false⟩)]
 requests := []
 history := []
 right := 1
 left := 1
 walk := 1
 seats := 1
 k := 1
 radius := 1
 gamma := 1/2
 beta := 1
 gap := 1
 warmup := 0
 home := fun z => if z then 1 else 0
 zoneRight := 1
 zoneLeft := 1
 flowCost := fun i j => if i=j then 0 else 1
 theta := 1
 waiting := 1
 reliability := 7/8
 intensity := fun _ _ => 1/2
 valid := by norm_num
 distinct := by simp
 operating := by norm_num
 roots := by
  intro z m
  have e : m.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ m.isLt)
  norm_num [e,Nat.factorial]
def quiet : Plan P := fun _ _ => []
theorem completeAll : PlanGraph.Reachable (model P) D quiet () := by
  refine ⟨quiet,?_,rfl,rfl⟩
  intro _ _
  exact Or.inr rfl
theorem unique (x : Plan P) (h : (model P).feasible D x) : x = quiet := by
  funext a b
  have ha := h a b
  cases he : x a b with
  | nil => rfl
  | cons w tail =>
    rw [he] at ha
    have hn : nextEvent D (initial D) = none := rfl
    have ht := ha.1.2
    rw [hn] at ht
    contradiction

end Warmup

namespace Manuscript
abbrev Models := ∀ p : GParam, ModelJudge.Model (GInput p) (GPlan p) (GValue p)
open Warmup

/-- The manuscript (L87) declares a strictly positive warm-up duration.
    It is an input of the whole replay, before even the first event.
    The single-relocation AST only describes the downstream optimizer
    and never binds this parameter. Keep the source field and its domain
    explicitly, without assuming that relocation ever occurs. -/
structure ReplayHeader where
  warmup : ℝ
  positive : 0 < warmup

def Preserves (s : Models) : Prop :=
  ∀ (p : GParam) (d : GInput p) (x : (s p).Raw d), (s p).feasible d x →
    ∃ input : ReplayHeader, input.warmup = d.warmup

theorem rejected : ¬ ∃ s : Models,
    (∀ p, PlanGraph.Equivalent (WholeReference.model p) (s p)) ∧ Preserves s := by
  rintro ⟨s,eqv,h⟩
  obtain ⟨x,hx,_,_⟩ := ((eqv P).2 D trivial quiet ()).mp completeAll
  obtain ⟨input,bind⟩ := h P D x hx
  have pos := input.positive
  rw [bind] at pos
  exact lt_irrefl (0:ℝ) pos
end Manuscript
#print axioms Manuscript.rejected
