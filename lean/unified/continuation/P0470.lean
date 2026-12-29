import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace TerminalWait
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

/- One truck-drone pair goes straight from the depot to the terminal.
   The reference checks the terminal waiting entry only for nonnegativity.
   The submission forces it to zero; the mismatch is outside the departure
   domain, not a change in the physical trip time. -/
abbrev p : Parameter := ⟨0,1,0⟩
def d : Input p where
  eligible := ∅
  road := fun _ _ => 0
  flight := fun _ _ => 0
  speed := fun _ _ _ => 1
  airSpeed := 1
  battery := 1
  truckCap := 1
  droneCap := 1
  bigM := 1
  demand := fun _ => 0
  service := fun _ => 0
  airService := fun _ => 0
  low := fun _ => 0
  high := fun _ => 1
  launch := 0
  retrieve := 0
  latest := 1
  roadCost := 1
  airCost := 1
  fixedCost := 1
  earlyCost := 0
  lateCost := 1
  returnCost := fun _ => 2
def x : Decision p where
  together := fun _ i j => decide (i.val = 0 ∧ j.val = 1)
  truck := fun _ _ _ => false
  drone := fun _ _ _ => false
  servedByDrone := fun _ _ => false
  deploy := fun _ => false
  waiting := fun _ _ i => if i.val = 1 then 1 else 0
  payload := fun _ _ => 0
  energy := fun _ _ => 0
  truckTime := fun _ _ _ => 0
  droneTime := fun _ _ _ => 0
  ready := fun _ _ _ => 0
  serve := fun _ _ => 0
  early := fun _ _ => 0
  late := fun _ _ => 0
  returnLate := fun _ _ => 0
  before := fun _ _ => false
  afterWindow := fun _ _ => false
  retrieval := fun _ _ _ => false

theorem legal : (model p).accepts d := by norm_num [model,d]
theorem good : (model p).feasible d x := by
  have nodes (i : Node p) : i = depot ∨ i = terminal := by
    have hi : i.val < 2 := i.isLt
    by_cases h : i.val = 0
    · exact Or.inl (Fin.ext h)
    · apply Or.inr
      apply Fin.ext
      change i.val = 1
      omega
  have no (i : Node p) : ¬ cust i := by
    intro h
    exact (nodes i).elim h.1 h.2
  have zero (i : Node p) : ¬ (i ≠ depot ∧ i ≠ terminal) := no i
  have te : (terminal : Node p).val = 1 := rfl
  have de : (depot : Node p).val = 0 := rfl
  have se : (terminal : Node p) ≠ depot := by decide
  have sum (f : Node p → ℝ) : (∑ i, f i) = f depot + f terminal := Fin.sum_univ_two f
  refine ⟨⟨?_,fun _ _ _ => rfl,?_,fun i h => (no i h).elim⟩,?_,?_,?_,?_⟩
  · intro k i j hij
    rcases nodes i with rfl|rfl <;> rcases nodes j with rfl|rfl <;>
      simp [x,te,de,arc,se,se.symm] at hij ⊢
  · intro k
    refine ⟨?_,?_,?_⟩
    · intro m hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl <;> norm_num [outFlow,inFlow,x,sum,te,de,bit,no]
    · simp only [zero,ite_false,Finset.sum_const_zero]
      simp [x,bit]
    · simp [zero,d]
  · intro k
    constructor
    · intro i
      norm_num [box,x,d,outFlow,fliesOut,bit]
    · intro i j _
      simp [d]
  · intro s k i j hij
    have hi := (nodes i).resolve_right hij.1
    subst i
    simp [timing,d,x,within,fliesOut,fliesIn,outFlow,bit,de]
    split <;> norm_num
  · intro s i
    rcases nodes i with rfl|rfl <;> norm_num [serviceTime,x,d,no,de,te]
  · intro s k
    norm_num [endDay,x,d,zero,fliesIn]

theorem bad (y : (submitted p).Raw d) (h : (submitted p).feasible d y)
    (he : (submitted p).observe d y = x.toPlan) : False := by
  change y.1 = x.toPlan at he
  have hh := h.2.2.2.2.2.1 0
  have eq := (((hh.1 0).2 terminal).1.2 (not_not.mpr rfl)).1
  change y.1.waiting 0 0 terminal = 0 at eq
  rw [he] at eq
  exact one_ne_zero eq
end
end TerminalWait
open TerminalWait
theorem verified : ¬ (∀ q : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model q) (submitted q)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d legal x.toPlan ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  exact bad y hy he
#print axioms verified
