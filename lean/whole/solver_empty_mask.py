"""Convert a zero sum of indicators to absence of every eligible choice.

The comparison retains masked coordinates and their zero constraints,
normalizes conditional bounds, and commutes finite sums in the cost.
"""


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin",)


def applicable(reference, compiled):
    return (compiled.get("observe") == "x"
            and all(kw in reference for kw in ("def serveOnce", "def domains", "def minimumFleet",
                                                "def allocationLink", "def totalCost"))
            and all(kw in compiled.get("feasible", "") for kw in (".eligible", ".fleet", "∑", "Nat")))


def source(reference, compiled):
    return _SOURCE


_SOURCE = """open WholeReference

private theorem emptyMask {α : Type} [Fintype α] (b : α → Bool) :
    (∑ i, if b i then (1:Nat) else 0) = 0 ↔ ∀ i, b i = false := by
  simp [Finset.sum_boole,Finset.card_eq_zero,Finset.ext_iff]

private theorem whenFalse (b : Bool) (P : Prop) :
    (if b then True else P) ↔ (b = false → P) := by cases b <;> simp

private theorem whenTrue (b : Bool) (P : Prop) :
    (if b then P else True) ↔ (b = true → P) := by cases b <;> simp

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1500000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : GPlan p), (gold p).feasible d x ↔ (submitted p).feasible d x)
        (same : ∀ d (x : GPlan p), (gold p).value d x = (submitted p).value d x) => ?_) ?rows ?cost
    case cost =>
      intro d x
      dsimp only [gold,WholeReference.model,submitted,totalCost]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j i => if d.eligible i j then d.directCost i j * x.allocation i j else 0)]
      all_goals exact add_assoc _ _ _
    case rows =>
      intro d x
      dsimp only [gold,WholeReference.model,submitted,serveOnce,facilityLimit,
        allocationLink,routeLink,countFleet,minimumFleet,domains]
      simp only [whenFalse,whenTrue,emptyMask,ge_iff_le,mul_comm d.vehicleCap]
      constructor
      · rintro ⟨s,c,a,r,f,l,o,t,w,b,z⟩
        exact ⟨o,t,w,b,z,s,c,a,r,fun i => (f i).symm,l⟩
      · rintro ⟨o,t,w,b,z,s,c,a,r,f,l⟩
        exact ⟨s,c,a,r,fun i => (f i).symm,l,o,t,w,b,z⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x hx => ⟨x,(rows d x).mp hx,rfl,(same d x).symm⟩
    · exact fun d _ x hx => ⟨x,(rows d x).mpr hx,rfl,same d x⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
