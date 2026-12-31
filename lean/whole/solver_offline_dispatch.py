"""Probe whether public generation is constrained for an offline unit.

On a single bus the online generator supplies zero power and is lost
in the only contingency. The other machine is offline. A candidate
may check the link from internal dispatch to reported generation only
when the generator is online. The reported active power can then differ
even when all internal dispatch and penalty variables vanish.
"""

IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.NormNum")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "(Prod.fst x)"
            and all(s in reference for s in (
                "structure Generator", "structure State", "structure Run", "structure Plan",
                "private def genOn", "private def bounds", "private def response",
                "private def interpolation", "private def valid", "x.active g = 0"))
            and all(s in rows for s in (".online", ".active", ".reactive", ".outage", ".sampleMW")))


def source(reference, compiled):
    if not applicable(reference, compiled):
        raise ValueError("expected a projected dispatch plan with contingency states")
    return _PROOF


_PROOF = """
open WholeReference
open private valid genOn bounds from WholeReference

private abbrev point : GParam := ⟨1,2,0,1,0,0,fun _ => 1⟩
private def grid : Input point where
  base := 1
  reference := 0
  busNumber := fun _ => 1
  area := fun _ => 1
  voltageBase := fun _ => 1
  loV := fun _ _ => 1
  hiV := fun _ _ => 1
  branch := Fin.elim0
  gen := fun g => ⟨0,if g.val = 0 then "A" else "B",decide (g.val = 0),0,1,0,1,0⟩
  outage := fun _ => .inr 0
  load := Fin.elim0
  fixedShunt := Fin.elim0
  switched := fun _ => false
  blockCount := fun _ _ => 0
  blockSusceptance := fun _ _ => 0
  sampleMW := fun _ _ => 0
  sampleCost := fun _ _ => 0

private def dispatch : Plan point where
  active := fun g => if g.val = 0 then 0 else 1
  reactive := fun _ => 0
  shunt := fun _ _ => 0

private theorem adm : (gold point).accepts grid := by
  norm_num [gold,WholeReference.model,valid,grid,point,I,G,E,K,Function.Injective,Fin.forall_fin_succ,
    Fin.ext_iff]
  all_goals decide

private theorem allOption {A : Type} {P : Option A → Prop} :
    (∀ k, P k) ↔ P none ∧ (∀ a, P (some a)) := by
  constructor
  · exact fun h => ⟨h none,fun a => h (some a)⟩
  · rintro ⟨n,s⟩ (_|a)
    · exact n
    · exact s a

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1400000 =>
    apply Pilot.Finding.different
    intro h
    let x : (submitted point).Raw grid := (dispatch,fun _ _ => (1:ℝ),
      fun _ => (fun _ => ((1:ℝ),(0:ℝ)),fun _ => ((0:ℝ),(0:ℝ)),fun _ _ => ((0:ℝ),(0:ℝ)),
        (0:ℝ),fun _ _ => (0:ℝ)))
    refine PlanGraph.candOnly (a := gold point) (b := submitted point) grid x adm ?_ ?_ (h point)
    · dsimp only [submitted,x,point]
      norm_num [grid,dispatch,point,I,G,E,K,allOption,Fin.forall_fin_succ,Fin.exists_fin_succ,
        Fin.sum_univ_succ]
    · rintro ⟨v,hv,hp,_⟩
      have z := ((hv.2.2.2 none).1.2.1 1)
      have hact := congrArg (fun y : Plan point => y.active 1) hp
      change (v.state none).active 1 = dispatch.active 1 at hact
      norm_num [grid,point,genOn,dispatch] at z hact
      exact zero_ne_one (z.1.symm.trans hact)
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
