"""Eliminate an auxiliary binary product from directed flow constraints.

Three linear inequalities characterize conjunction. Reconstruct it for
the forward transfer and recover it by function extensionality in the
reverse transfer. Compare integer balance rows with their real casts.
"""


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.NormNum")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "(Prod.fst x)"
            and all(token in rows for token in ("Prod.snd", "Int", ".attached", ".used"))
            and all(token in reference for token in
                    ("def outgoing", "def incoming", "def bit", "def feasible", "&& x.attached")))


def source(reference, compiled):
    return _SOURCE


_SOURCE = """open WholeReference

private def lit (b : Bool) : Int := if b then 1 else 0
private theorem linear (a b z : Bool) :
    (lit z ≤ lit a ∧ lit z ≤ lit b ∧ lit z ≥ lit a + lit b - 1) ↔ z = (a && b) := by
  cases a <;> cases b <;> cases z <;> decide
private theorem implies (a b : Bool) : lit a ≤ lit b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private theorem iEq (a b : Int) : (a = b) ↔ (a:ℝ) = (b:ℝ) := Int.cast_inj.symm
private theorem iLe (a b : Int) : (a ≤ b) ↔ (a:ℝ) ≤ (b:ℝ) := Int.cast_le.symm

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1600000 =>
    apply Pilot.Finding.equivalent
    intro p
    let aux (x : GPlan p) := fun s i e => x.used s i e && x.attached s i
    refine (fun (rows : ∀ d (x : GPlan p) z, (submitted p).feasible d (x,z) ↔
        (gold p).feasible d x ∧ z = aux x) (cost : ∀ d x,
        (submitted p).value d (x,aux x) = (gold p).value d x) => ?_) ?rows ?cost
    case cost =>
      intro d x
      rfl
    case rows =>
      intro d x z
      dsimp only [gold, WholeReference.model, submitted, feasible, outgoing, incoming]
      simp only [show ∀ b : Bool, (if b = true then (1:Int) else 0) = lit b from fun b => rfl,
        linear]
      simp only [implies]
      simp only [ge_iff_le, iEq, iLe, lit, Int.cast_sum, Int.cast_ite, Int.cast_sub, Int.cast_neg,
        Int.cast_zero, Int.cast_one, Int.cast_mul, ite_mul, one_mul, zero_mul, bit]
      constructor
      · rintro ⟨flow,cap,attach,unique,serve,active,auxRow⟩
        exact ⟨⟨flow,cap,fun s i e h => ⟨attach s i e h,active s i e h⟩,unique,serve⟩,
          funext fun s => funext fun i => funext fun e => auxRow s i e⟩
      · rintro ⟨⟨flow,cap,link,unique,serve⟩,rfl⟩
        exact ⟨flow,cap,fun s i e h => (link s i e h).1,unique,serve,
          fun s i e h => (link s i e h).2, fun _ _ _ => rfl⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x h => ⟨(x,aux x),(rows d x _).mpr ⟨h,rfl⟩,rfl,cost d x⟩
    · rintro d _ ⟨x,z⟩ h
      obtain ⟨ok,rfl⟩ := (rows d x z).mp h
      exact ⟨x,ok,rfl,(cost d x).symm⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
