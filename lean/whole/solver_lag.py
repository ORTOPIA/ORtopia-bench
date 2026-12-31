"""Turn equality-filtered sums into zero-extended Hankel samples.

The inner sum is exact even out of bounds. Transfer the past and future
rows separately, then use the feasible acceleration equation to replace
an explicit quadratic penalty. The selector for the last output channel
is a Fin equality on one side and an equality of values on the other.
"""


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin",)


def applicable(reference, compiled):
    return (compiled.get("observe") == "x"
            and all("private def " + t + " " in reference for t in
                    ("sample", "hankel", "spacing", "lastSpeed", "predicted", "localCost"))
            and all(t in compiled.get("feasible", "") for t in
                    ("∑", ".recordedControl", ".recordedOutput", ".copied", ".acceleration"))
            and all(t in compiled.get("value", "") for t in ("∑", ".acceleration", ".pastOutput")))


def source(reference, compiled):
    return _SOURCE


_SOURCE = """open WholeReference
open private sample hankel lastSpeed spacing predicted localCost from WholeReference

private theorem recover {n : Nat} (a : Fin n → ℝ) (r c : Nat) :
    sample a (r+c) = ∑ t, if t.val = c+r then a t else 0 := by
  rw [Nat.add_comm c]
  by_cases h : r+c < n
  · let i : Fin n := ⟨r+c,h⟩
    simp only [show ∀ t : Fin n, t.val = r+c ↔ t = i from
      fun t => ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩]
    simp [sample,h,i]
  · have ne : ∀ t : Fin n, t.val ≠ r+c := fun t e => h (e ▸ t.isLt)
    simp [sample,h,ne]

private theorem last_eq {p : GParam} (i : I p) (y : Y p i) :
    y = spacing i ↔ y.val = p.followers i + 1 := Fin.ext_iff

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1600000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : GPlan p), (gold p).feasible d x ↔ (submitted p).feasible d x)
        (cost : ∀ d (x : GPlan p), (gold p).feasible d x →
            (gold p).value d x = (submitted p).value d x) => ?_) ?rows ?cost
    case rows =>
      intro d x
      dsimp only [gold, WholeReference.model, submitted, predicted, hankel]
      simp only [recover]
      constructor
      · rintro ⟨h,k⟩
        exact ⟨fun i c => congrFun (h i).1.symm c,
          fun i t => ((h i).2.2 t).2.2.1.symm,fun i t => ((h i).2.2 t).2.1.symm,
          fun i t => ((h i).2.1 t).1, fun i t => ((h i).2.1 t).2, fun i t => ((h i).2.2 t).1,
          fun i j t e => k i j e.symm t,fun i t => ((h i).2.2 t).2.2.2.2.2,
          fun i t => ⟨((h i).2.2 t).2.2.2.1,((h i).2.2 t).2.2.2.2.1⟩⟩
      · rintro ⟨a,b,c,f,g,h,k,l,m⟩
        exact ⟨fun i => ⟨(funext (a i)).symm,fun t => ⟨f i t,g i t⟩,fun t =>
          ⟨h i t,(c i t).symm,(b i t).symm,(m i t).1,(m i t).2,l i t⟩⟩,
          fun i j e t => k i j t e.symm⟩
    case cost =>
      intro d x hx
      have acc : ∀ i t, x.acceleration i t =
          hankel (p:=p) (i:=i) (d.recordedControl i) (x.coefficient i) (p.past+t.val) :=
        fun i t => ((hx.1 i).2.2 t).2.2.1
      dsimp only [gold, WholeReference.model, submitted, localCost]
      simp only [acc, predicted, hankel, recover, last_eq] <;> rfl
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x h => ⟨x,(rows d x).mp h,rfl,(cost d x h).symm⟩
    · intro d _ x h
      have g := (rows d x).mpr h
      exact ⟨x,g,rfl,cost d x g⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
