"""Look for observations exposing a non-edge in a minimum-cut contract.

Two vertices suffice to verify every nontrivial partition explicitly.
The singleton convention is kept separate from the computed cut. A
difference is certified only if no reference observation can expose
the submitted retained loop.
"""
from whole import solver_witness
from whole.open_helpers import TACTIC


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "x"
            and all(token in rows for token in (".connectivity", ".retained", "List.foldr"))
            and all(token in reference for token in
                    ("private def cutSize", "private def splits", "private def legal",
                     "retained := fun", "inductive Level", "connectivity :")))


def trial(reference, compiled, index=0):
    if not applicable(reference, compiled) or type(index) is not int or index < 0:
        raise ValueError("invalid cut trial")
    preamble = "" if index and solver_witness._private_domain(reference) else TACTIC
    return preamble + _TRIAL.replace("Trial0", f"Trial{index}")


_TRIAL = """namespace Trial0
open WholeReference
private abbrev p0 : GParam := ⟨2,1⟩
private def d0 : GInput p0 := ⟨[(0,1)],fun _ => 0,
  fun w => if w 0 && w 1 then .finite 1 else .top⟩
private def a0 : GPlan p0 := ⟨fun i => decide (i = 0),fun i => decide (i = 1),
  fun e => decide (e.1 = e.2)⟩

def sampleInput : Option (Sigma GInput) := some ⟨p0,d0⟩
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 1000000 =>
    refine some ⟨p0,d0,?_⟩
    dsimp only [gold,WholeReference.model]
    have q := True.intro
    ortopia_open q [legal,cutSize,splits]
    refine ⟨by decide,by decide,?_⟩
    intro w hw
    refine ⟨fun i => decide (i = 0),?_,?_,?_⟩
    · cases h0 : w 0 <;> cases h1 : w 1 <;>
        norm_num [Vertex,p0,Fin.exists_fin_succ,h0,h1,Fin.succ_zero_eq_one] at hw ⊢
    · cases h0 : w 0 <;> cases h1 : w 1 <;>
        norm_num [Vertex,p0,d0,Fin.exists_fin_succ,h0,h1,Fin.succ_zero_eq_one] at hw ⊢
    · intro t ht
      cases h0 : t 0 <;> cases h1 : t 1 <;>
        norm_num [Vertex,p0,d0,Fin.exists_fin_succ,h0,h1,Fin.succ_zero_eq_one] at ht ⊢
      all_goals simp [List.filter_cons,h0,h1,ht.1,ht.2]
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1600000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold p0) (b := submitted p0)
      d0 a0 (admitted.get (by rfl)).2.property ?_ ?_ (h p0)
    · dsimp only [submitted,d0,a0,p0]
      norm_num [p0,Vertex,Edge,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.succ_zero_eq_one]
      all_goals intro w
      all_goals cases h0 : w 0 <;> cases h1 : w 1 <;> norm_num [h0,h1]
    · rintro ⟨y,hy,hp,hv⟩
      have bad := congrArg (fun z : GPlan p0 => z.retained (0,0)) hp
      change false = true at bad
      contradiction
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome
"""
