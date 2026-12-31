"""Separate policy evaluation from optimality over nondominated actions.

Offer either nothing or one guaranteed sale at unit fare. Every offer has
equal purchase probability and income, so neither is dominated. Evaluate
the always-empty action at the last seat and period, then exclude every
lift with the same reported value by the alternative action's lower bound.
"""


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "(Prod.fst x)"
            and "BoundaryVariants.model" in reference
            and "List (Finset " in compiled.get("raw_type", "")
            and all(t in rows for t in ("List.toFinset", "List.get", ".chance", ".fare",
                                        ".arrival", "Fin.castSucc")))


def profile(reference, compiled):
    return "offer-optimum" if applicable(reference, compiled) else None


def trial(reference, compiled, index=0):
    if type(index) is not int or index < 0 or not applicable(reference, compiled):
        raise ValueError("invalid offer-optimum probe")
    return _TRIAL.replace("Trial0", f"Trial{index}")


_TRIAL = """namespace Trial0
open BoundaryVariants
private abbrev p0 : GParam := ⟨1,1,1⟩
private def d0 : GInput p0 := ⟨fun _ => 1,fun s i => if i ∈ s then 1 else 0,
  fun s => if 0 ∈ s then 0 else 1,1⟩
private def x0 : GPlan p0 := fun _ _ => ∅
private def offers : List (Offer p0) := [∅,{0}]
private def revenue : Fin 2 → Fin 2 → ℝ := fun _ _ => 0
private theorem either (s : Offer p0) : s = ∅ ∨ s = {0} := by
  by_cases h : 0 ∈ s
  · right
    ext i
    rw [Subsingleton.elim i 0]
    simp [h]
  · left
    ext i
    rw [Subsingleton.elim i 0]
    simp [h]
private theorem nd (s : Offer p0) : nondominated d0 s := by
  rintro ⟨a,_,_,e⟩
  simp only [income,probability,d0,mul_one] at e
  rcases e with h|h
  · exact not_lt_of_ge h.1 h.2
  · exact not_lt_of_ge h.2 h.1
def sampleInput : Option (Sigma GInput) := some ⟨p0,d0⟩
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 400000 =>
    refine some ⟨p0,d0,?_⟩
    refine ⟨by decide,fun _ => zero_le_one,fun _ _ _ => le_rfl,zero_le_one,le_rfl,?_,?_⟩
    · intro s i
      dsimp [d0]
      split <;> simp_all
    · intro s
      rcases either s with rfl|rfl <;> norm_num [probability,d0]
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1350000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold p0) (b := submitted p0)
      d0 (x0,offers,revenue) (admitted.get (by rfl)).2.property ?_ ?_ (h p0)
    · dsimp only [submitted]
      refine ⟨?_,?_,?_,?_,fun _ _ => le_rfl,fun _ => rfl,fun _ => rfl,?_⟩
      · intro s
        refine iff_of_true ?_ ?_
        · rcases either s with rfl|rfl <;> simp [offers]
        · simpa only [nondominated,income,probability,d0,mul_one,one_mul,ge_iff_le,gt_iff_lt] using nd s
      · norm_num [offers,p0]
        decide
      · norm_num [d0]
        decide
      · intro t k
        exact ⟨⟨0,by decide⟩,rfl⟩
      · intro t k
        norm_num [x0,revenue]
    · rintro ⟨y,hy,hp,hv⟩
      change y.revenue (Fin.last 1) (Fin.last 1) = 0 at hv
      have best := (hy.2.2.2 0 0).2.2 {0} (nd {0})
      have edge : y.revenue 0 (Fin.succ (0:Fin 1)) = 0 := hy.2.2.1 0
      have base : y.revenue 0 0 = 0 := hy.1
      change offerValue d0 (y.revenue 0 (Fin.succ (0:Fin 1))) (y.revenue 0 0) {0} ≤
        y.revenue (Fin.last 1) (Fin.last 1) at best
      rw [edge,base,hv] at best
      norm_num [offerValue,d0,income,probability] at best
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome
"""
