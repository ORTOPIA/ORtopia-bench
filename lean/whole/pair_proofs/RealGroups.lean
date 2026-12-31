import PlanGraph
import Submission
import Mathlib.Data.Real.Basic
set_option autoImplicit false
namespace GroupWeights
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
private abbrev param : GParam := ⟨ops,1,1,1,1⟩
private def data : GInput param := ⟨fun _ _ => true, fun _ _ => z⟩
private def decision : Contract.Decision param := ⟨fun _ _ => z, fun _ _ _ => o, fun _ _ => ((1,1) : R), z⟩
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
    have bad := hy.2.2.2.2.1 0 0
    have hw : y.weight = fun _ _ _ => o := hp.2.1
    rw [hp.2.2, hw] at bad
    exact (by decide : ¬ (((1,1) : R) = (1,0))) bad

-- Only member coordinates occur in the observation and the distortion.
def pad {p : GParam} (d : Data p) (x : Decision p) : Decision p :=
  { x with weight := fun g i r => if d.member g i then x.weight g i r else 0 }

theorem maskTwice {α : Type} (m : Bool) (a b : α) :
    (if m then (if m then a else b) else b) = (if m then a else b) := by
  cases m <;> rfl

theorem commutative (p : GParam) (comm : ∀ a b : p.num.R, a*b = b*a)
    (nz : (0 : p.num.R) ≤ 0) : Equivalent (gold p) (submitted p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d _ x hx
    change Decision p at x
    rcases hx with ⟨hl,hn,hm,hc,hp,hw,_⟩
    refine ⟨pad d x, ⟨hc, ?_, hp, ?_, ?_, ?_⟩, ?_, rfl⟩
    · intro g i r
      by_cases h : d.member g i = true
      · simpa only [pad, h, if_true] using hw g i r h
      · simpa only [pad, h, if_false] using nz
    · intro g i h
      simpa only [pad, h, if_true] using hn g i h
    · intro g r
      have eq := hm g r
      rw [comm] at eq
      simpa only [pad, maskTwice] using eq
    · change (Reference.model p).distortion d (pad d x)
      dsimp only [Reference.model, pad] at hl ⊢
      convert hl using 1
      congr 1
      funext g
      congr 1
      funext i
      cases h : d.member g i <;> simp [h]
    · dsimp only [submitted, gold, asModel, pad]
      simp only [maskTwice]
  · intro d _ x hx
    change Decision p at x
    rcases hx with ⟨hc,hw,hp,hn,hm,hl⟩
    refine ⟨x, ⟨hl,hn,?_,hc,hp,fun g i r _ => hw g i r,trivial⟩, rfl, rfl⟩
    intro g r
    exact (comm _ _).trans (hm g r)

theorem realGraph (i j k l : Nat) :
    let p : GParam :=
      ⟨⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance⟩, i, j, k, l⟩
    Equivalent (gold p) (submitted p) :=
  commutative _ (fun a b : ℝ => mul_comm a b) (le_refl (0:ℝ))
end
end GroupWeights
#print axioms GroupWeights.operatorGap
#print axioms GroupWeights.commutative
#print axioms GroupWeights.realGraph
