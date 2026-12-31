"""Probe the orientation of a public edge table on a two-vertex graph.

A symmetric plan can use two units in each direction. If the public
observation keeps only the canonical direction, the reverse entry is
identically zero on all reference lifts, regardless of their costs.
"""
from whole import solver_inputs, solver_witness


IMPORTS = solver_witness.IMPORTS


def applicable(reference, compiled):
    sizes = solver_inputs._fields(reference, "Parameter", "p")
    fields = solver_inputs._fields(reference, "Input", "d")
    return (compiled.get("observe") == "x" and "Option (Fin" in compiled.get("feasible", "")
            and len(sizes) == 2 and all(f.result in solver_inputs._NAT for f in sizes)
            and [len(f.args) for f in fields] == [1, 1, 0, 0, 2, 2]
            and "Option (Fin" in reference and "abbrev Plan" in reference
            and all(f.result == "ℝ" for f in (fields[1], fields[3], fields[4], fields[5])))


def trial(reference, compiled, index=0):
    if not applicable(reference, compiled) or type(index) is not int or index < 0:
        raise ValueError("invalid orientation probe")
    return _TRIAL.replace("Trial@", f"Trial{index}")


_TRIAL = """namespace Trial@
private theorem optionalAll (P : Option (Fin 1) → Prop) :
    (∀ i, P i) ↔ P none ∧ P (some 0) := by
  refine ⟨fun h => ⟨h none, h (some 0)⟩, ?_⟩
  rintro h (_|i)
  · exact h.1
  · rw [show i = 0 from Subsingleton.elim _ _] <;> exact h.2

def sampleInput : Option (Sigma GInput) := by
  first
  | ortopia_try 60000 =>
    let p : GParam := ⟨1,1⟩
    let d : GInput p := ⟨fun _ => 0, fun _ => 1, 1, 1, fun _ _ => 0, fun _ _ => 0⟩
    exact some ⟨p,d⟩
  | exact none
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 250000 =>
    let z := sampleInput.get (by rfl)
    refine some ⟨z.1,z.2,?_⟩
    dsimp only [z, sampleInput, Option.get]
    refine ⟨zero_lt_one, fun _ => zero_lt_one, ?_, ?_, ?_⟩
    · intro c
      have hc : c = 0 := Subsingleton.elim _ _
      subst c
      refine ⟨⟨0,rfl⟩,?_⟩
      change (1:ℝ) + 0 ≤ 1
      norm_num
    · intro i j hne
      rfl
    · intro i j hne
      exact (hne (Subsingleton.elim _ _)).elim
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 600000 =>
    apply Pilot.Finding.different
    intro h
    let z := admitted.get (by rfl)
    let p := z.1
    let d := z.2.val
    let x : (submitted p).Raw d := fun e => if e.1 = e.2 then 0 else 2
    refine PlanGraph.candOnly (a := gold p) (b := submitted p) d x z.2.property ?_ ?_ (h p)
    · dsimp only [submitted, x, d, p, z, admitted, sampleInput, Option.get]
      all_goals norm_num [optionalAll, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
      all_goals intro s hs
      all_goals
        obtain ⟨v,hv⟩ := Finset.card_pos.mp hs
        have eq : s = {0} := by
          ext i
          have hi : i = 0 := Subsingleton.elim _ _
          have hv' : v = 0 := Subsingleton.elim _ _
          subst v
          simp [hi, hv]
        subst s
        exact ⟨1,by norm_num⟩
    · rintro ⟨y,hy,hp,hv⟩
      have bad := congrFun hp (some (0 : Fin 1), none)
      change (0:ℝ) = 2 at bad
      norm_num at bad
  | exact .unknown
end Trial@
#print axioms Trial@.finding
#print axioms Trial@.admitted
#reduce Trial@.finding.status
#reduce Trial@.sampleInput.isSome
#reduce Trial@.admitted.isSome
"""
