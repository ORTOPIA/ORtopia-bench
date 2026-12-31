"""Find off-by-one dispatch requirements on the root of a policy tree.

The empty history on a one-period system starts at date one. A public plan
with no dispatch at date zero is rejected by a row that asks for an actual
dispatch at every zero-based index. No objective comparison is needed.
"""

IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.NormNum")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "x"
            and compiled.get("raw_type") in ("(GPlan p)", "(WholeReference.Plan p)")
            and all(t in reference for t in ("structure Dispatch", "structure Policy", "def eligible",
                                             "def observation", "def operating", "Option (Dispatch p)",
                                             "History p", "start h ≤ t", "def radial"))
            and all(t in rows for t in (".dispatch", "Fin.val", "Option.some", ".periods")))


def source(reference, compiled):
    if not applicable(reference, compiled):
        raise ValueError("expected a dated dispatch option on scenario histories")
    return _PROOF


_PROOF = """
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators

private abbrev point : GParam := ⟨1,0,0,1,1,1,fun _ => 0⟩

private def data : Input point where
  tail := Fin.elim0
  head := Fin.elim0
  atGenerator := fun _ => 0
  atBattery := Fin.elim0
  activeDemand := fun _ _ => 0
  reactiveDemand := fun _ _ => 0
  resistance := fun _ => 0
  reactance := fun _ => 0
  thermal := fun _ => 0
  minVoltage := fun _ => 0
  maxVoltage := fun _ => 0
  maxActive := fun _ => 0
  minReactive := fun _ => 0
  maxReactive := fun _ => 0
  rampDown := fun _ => 0
  rampUp := fun _ => 0
  energyCapacity := fun _ => 0
  powerCapacity := fun _ => 0
  initialEnergy := fun _ => 0
  slope := fun _ _ => 0
  intercept := fun _ _ => 0
  step := fun _ => 1
  investCost := fun _ => 0
  penalty := 0
  linearCost := fun _ => 0
  quadraticCost := fun _ => 0
  failed := fun _ => .inr 0
  recovery := fun _ => 0
  waitingMass := fun _ => 1
  scenarioMass := fun _ => 1
  bigM := 0

private def idle : Dispatch point :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
   fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
   fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

private def plan : Policy point := ⟨fun _ => 0, fun _ _ => idle⟩

private theorem feasible : (gold point).feasible data plan := by
  refine ⟨fun b => Fin.elim0 b, ?_⟩
  intro h _ t _ _
  refine ⟨?_, fun e => Fin.elim0 e, ?_, fun b => Fin.elim0 b⟩
  · intro i
    refine ⟨?_, ?_, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
    all_goals
      change _ = (0:ℝ) - 0
      norm_num [plan,data,idle,B,G,point,Fin.sum_univ_succ]
  · intro g _
    refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
    · exact le_of_eq (zero_mul _).symm
    · exact le_of_eq (zero_mul _)
    · exact le_of_eq (zero_mul _).symm
    · intro ht
      have ht' : t.val < 1 := t.isLt
      omega

private theorem accepted : (gold point).accepts data := by
  refine ⟨by decide, ⟨rfl,?_⟩, le_rfl, fun _ => ⟨zero_lt_one,zero_le_one⟩, ?_,
    fun _ => zero_le_one, ?_, fun _ => ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩,
    fun _ => le_rfl, fun e => Fin.elim0 e, fun b => Fin.elim0 b,
    plan, feasible.1, feasible.2 [] ?_⟩
  · intro i j
    rw [Subsingleton.elim i j]
  · norm_num [data,T,point,Fin.sum_univ_succ]
  · norm_num [data,O,point,Fin.sum_univ_succ]
  · exact True.intro

private theorem beforeStart : ((gold point).observe data plan).dispatch [] 0 = none := by
  change (if _ then some (plan.dispatch [] 0) else none) = none
  split
  · rename_i h
    exact (Nat.not_succ_le_zero 0 h.2.1).elim
  · rfl

private theorem atZero {q : Prop} (h : (0:Nat) ≤ 0 → q) : q := h le_rfl

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 420000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold point) (b := submitted point) data plan accepted feasible ?_ (h point)
    rintro ⟨y, hy, hp, _⟩
    change y = (gold point).observe data plan at hp
    subst y
    first
    | have row := hy.2 [] (by simp) 0
      apply atZero at row
      obtain ⟨v,hv,_⟩ := row
      exact Option.noConfusion (beforeStart.symm.trans hv)
    | have row := hy.1 [] (by simp) 0
      apply atZero at row
      obtain ⟨v,hv,_⟩ := row
      exact Option.noConfusion (beforeStart.symm.trans hv)
    | have row := hy [] (by simp) 0
      apply atZero at row
      obtain ⟨v,hv,_⟩ := row
      exact Option.noConfusion (beforeStart.symm.trans hv)
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
