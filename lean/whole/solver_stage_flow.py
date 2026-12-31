"""Probe time bounds and same-stage inventory in projected scheduling models.

Shape tests select proof attempts only. The time probe raises an auxiliary
peak without changing the observed plan. The stock probe checks a return
at exactly the departure time and rules out every candidate lift.
"""

from whole import boundary_probes, solver_conjunct, transfer_extensions


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.NormNum")


def _peak(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "(Prod.fst x)"
            and compiled.get("value") == "(Prod.snd x)"
            and compiled.get("raw_type") in ("((GPlan p) × (ℝ))", "((WholeReference.Plan p) × (ℝ))")
            and all(token in reference for token in
                    ("def pathOk ", "def assignmentOk ", "def timing ", "robotArrival",
                     "pickerVisits", "serviceOrderM", "∃ r, x.robotArrival"))
            and "Prod.snd x" in rows and ".robotArrival" in rows)


def _stock_row(reference, compiled):
    rows = compiled.get("feasible", "")
    if (compiled.get("observe") != "(Prod.fst x)"
            or not compiled.get("raw_type", "").startswith("((GPlan p) × ")
            or not all(t in reference for t in ("def depotOk ", "def readyGap ", "stockPerCar",
                                                 "serviceRecords", "def trainSize "))
            or not all(t in rows for t in (".inventory", ".endDepot", ".startDepot", ".consist"))):
        return None
    # Use only a bounded sequence of conjunction projections, never the row text.
    path = solver_conjunct.projection(rows, r"WholeReference\.Input\.inventory\b")
    return path if path and len(path) <= 128 else None


def applicable(reference, compiled):
    return _peak(reference, compiled) or _stock_row(reference, compiled) is not None


def source(reference, compiled):
    row = _stock_row(reference, compiled)
    if row is not None:
        return boundary_probes._DWELL + _RETURN.replace("@ROW@", row)
    if not _peak(reference, compiled):
        raise ValueError("Expected a projected scheduling model")
    # Re-elaborate only the installed reference witness. The original probe
    # for direct plans does not handle a private real-valued coordinate.
    return "section\n" + transfer_extensions._WAREHOUSE + _PEAK


_PEAK = r"""
private theorem liftConjunction {a b c d : Prop} (f : a → c) (g : b → d) :
    a ∧ b → c ∧ d := fun h => ⟨f h.1, g h.2⟩

-- Every row must be preserved, regardless of its position in the formula.
-- The identity covers rows independent of the private value. Only one-sided
-- lower bounds can use the other two proofs, including indexed lower bounds.
private theorem raiseBound {p : GParam} (d : GInput p) (x : GPlan p)
    {u v : ℝ} (uv : u ≤ v) :
    (submitted p).feasible d (x, u) → (submitted p).feasible d (x, v) := by
  dsimp only [submitted]
  repeat' first | exact id | apply liftConjunction
  all_goals first
    | exact fun h => le_trans h uv
    | exact fun h i => le_trans (h i) uv

open OrtopiaWarehouse

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  apply Pilot.Finding.different
  intro equiv
  have admitted : (gold size).accepts input := Nat.zero_lt_succ 0
  have transfer := (equiv size).2 input admitted
  obtain ⟨⟨y, u⟩, hy, hp, hu⟩ :=
    (transfer plan (1 : ℝ)).mp ⟨(plan, (1 : ℝ)), feasible, rfl, rfl⟩
  change y = plan at hp
  change u = (1 : ℝ) at hu
  subst y u
  have raised := raiseBound input plan (show (1 : ℝ) ≤ 2 by norm_num) hy
  obtain ⟨⟨x, v⟩, hx, he, hv⟩ :=
    (transfer plan (2 : ℝ)).mpr ⟨(plan, (2 : ℝ)), raised, rfl, rfl⟩
  change x = plan at he
  change v = (2 : ℝ) at hv
  subst x v
  obtain ⟨r, hr⟩ := hx.2.2.2.2.2.2
  change (1 : ℝ) = 2 at hr
  norm_num at hr
end
#print axioms finding
#reduce finding.status
"""


_RETURN = r"""
-- One train departs from and returns to one depot. All time offsets are
-- zero, including dwell, and no positive initial stock is available.
private def returnData : GInput stopP :=
  { stopD with inventory := fun _ => 0, dwell := 0 }

private theorem sameTrain (i j : Train stopP) : i = j := by
  change Fin 1 at i j
  exact Subsingleton.elim (α := Fin 1) i j

private theorem returnAccepted : (gold stopP).accepts returnData := by
  refine ⟨?_, ?_, ?_, fun h => Fin.elim0 h, fun a => Fin.elim0 a⟩
  all_goals norm_num [returnData, stopD]

private theorem returnFeasible : (gold stopP).feasible returnData stopX := by
  refine ⟨?_, ?_, fun a => Fin.elim0 a, fun h => Fin.elim0 h, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro k e
      norm_num [returnData, stopD, stopX]
    · intro k e f _
      norm_num [returnData, stopD, stopX]
    · intro i j e f hij
      exact (ne_of_lt hij (sameTrain i j)).elim
    · intro k u
      refine ⟨(0 : Fin 1), 1, ?_⟩
      norm_num [stationTime, returnData, stopD, stopX]
  · refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      exact (hij (sameTrain i j)).elim
    · intro i j _
      norm_num [readyGap, depart, trainSize, returnData, stopD, stopX]
    · intro i
      norm_num [readyGap, depart, trainSize, returnData, stopD, stopX,
                Train, stopP, Fin.sum_univ_one]
  · intro k u
    norm_num [trainSize, returnData, stopD, stopX, Record, stopP]

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  apply Pilot.Finding.different
  intro eqv
  refine PlanGraph.refOnly (a := gold stopP) (b := submitted stopP)
    returnData stopX returnAccepted returnFeasible ?_ (eqv stopP)
  rintro ⟨⟨x, aux⟩, feasibleLift, observed, _⟩
  change x = stopX at observed
  subst x
  have inventoryRow := feasibleLift@ROW@ (0 : Fin 1)
  have onlyTrain (f : Fin stopP.trains → ℝ) : (∑ i, f i) = f (0 : Fin 1) := by
    exact Fin.sum_univ_one (f : Fin 1 → ℝ)
  simp only [onlyTrain] at inventoryRow
  norm_num [returnData, stopD, stopX, stopP, Fin.sum_univ_one] at inventoryRow
end
#print axioms finding
#reduce finding.status
"""
