import PlanGraph
import Submission
import Mathlib.Data.Real.Basic
set_option autoImplicit false
namespace RateBalance
open PlanGraph Contract Pilot
noncomputable section
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  Contract.asModel p (Reference.model p)

-- Entrywise addition and order. Multiply the matrices [[a,b],[0,0]].
private abbrev R := Int × Int
private abbrev ops : Pilot.Numbers where
  R := R
  zero := ⟨(0,0)⟩
  one := ⟨(1,0)⟩
  add := ⟨fun x y => (x.1+y.1, x.2+y.2)⟩
  sub := ⟨fun x y => (x.1-y.1, x.2-y.2)⟩
  mul := ⟨fun x y => (x.1*y.1, x.1*y.2)⟩
  le := ⟨fun x y => x.1 ≤ y.1 ∧ x.2 ≤ y.2⟩
  lt := ⟨fun x y => x.1 < y.1 ∧ x.2 < y.2⟩
private abbrev z : R := (0,0)
private abbrev o : R := (1,0)
private abbrev param : GParam := ⟨ops,1,1,1⟩
private def data : GInput param := ⟨fun _ => z, fun _ => ((0,1) : R), fun _ _ => z, z, z, fun _ _ => true, fun _ _ => z, fun _ _ _ => z, fun _ _ _ => z, fun _ _ _ => z⟩
private def decision : Contract.Decision param := ⟨fun _ => o, z, fun _ => z⟩
theorem operatorGap : ¬ ∀ p, Equivalent (gold p) (submitted p) := by
  intro h
  refine PlanGraph.refOnly (a := gold param) (b := submitted param)
    data decision ?_ ?_ ?_ (h param)
  · dsimp only [gold, Contract.asModel, Reference.model, data]
    repeat' first | apply And.intro | (intro) | refine ⟨0, ?_⟩ | trivial
  · dsimp only [gold, Contract.asModel, Reference.model, data, decision]
    repeat' first | apply And.intro | (intro) | rfl | decide
  · rintro ⟨y, hy, hp, _⟩
    dsimp only [gold, Contract.asModel, Reference.model, submitted, data, decision] at hp hy
    simp only [Prod.mk.injEq, if_true] at hp
    have bad := hy.1
    rw [hp.1] at bad
    exact (by decide : ¬ (((0,1) : R) = (0,0))) bad

-- The only scalar requirement is symmetry of multiplication.
theorem commutative (p : GParam) (comm : ∀ a b : p.num.R, a*b = b*a) :
    Equivalent (gold p) (submitted p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d _ x hx
    change Decision p at x
    rcases hx with ⟨hb, ht, hn, hr, _⟩
    refine ⟨x, ⟨?_, hn, hr, ht⟩, rfl, rfl⟩
    have eq : (fun i => x.allocated i * d.rate i) = (fun i => d.rate i * x.allocated i) :=
      funext fun _ => comm _ _
    exact (congrArg (sum p.n) eq).trans hb
  · intro d _ x hx
    change Decision p at x
    rcases hx with ⟨hb, hn, hr, ht⟩
    refine ⟨x, ⟨?_, ht, hn, hr, trivial⟩, rfl, rfl⟩
    have eq : (fun i => d.rate i * x.allocated i) = (fun i => x.allocated i * d.rate i) :=
      funext fun _ => comm _ _
    exact (congrArg (sum p.n) eq).trans hb

theorem realGraph (i j k : Nat) :
    let p : GParam :=
      ⟨⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance⟩, i, j, k⟩
    Equivalent (gold p) (submitted p) :=
  commutative _ (fun a b : ℝ => mul_comm a b)
end
end RateBalance
#print axioms RateBalance.operatorGap
#print axioms RateBalance.commutative
#print axioms RateBalance.realGraph
