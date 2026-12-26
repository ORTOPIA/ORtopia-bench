import Repair
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false
noncomputable section
namespace Exact514
open MeasureTheory CensoredSales
open scoped BigOperators
variable {p : GParam} [MeasurableSpace p.Omega]

def bind (a : Data p) : Data p :=
  {a with raw := {a.raw with expect := fun _ f => ∫ w, f w ∂a.law}}

/-- Original 'law'. All joint lower orthants, not just the marginals. -/
def demandLaw (a : Data p) (l u : ℝ) (f : Fin p.nStore → ℝ → ℝ) : Prop :=
  ∀ t : Fin p.nPeriod → Fin p.nStore → ℝ,
    a.law {w | ∀ s i, a.raw.demand w s i ≤ t s i} =
      ∏ s : Fin p.nPeriod, ∏ i : Fin p.nStore, ENNReal.ofReal
        (∫ z in Set.Icc l (min u (t s i)), f i z)

/-- Original 'observable'. The journal already contains past shipments
    and censored sales. Stocks are determined by these same records. -/
def observable (a : Data p) (x : GPlan p) : Prop :=
  ∀ n : Nat, n < p.nPeriod → ∀ i : Fin p.nStore, ∀ b : ℝ,
    MeasurableSet {h : Fin n → (Stock p × Stock p) |
      x.ship (a.record (List.ofFn h)) i < b}

theorem result (a : Data p) (l u : ℝ) (f : Fin p.nStore → ℝ → ℝ)
    (hlaw : demandLaw a l u f) (x : GPlan p)
    (hd : (gold p).accepts (decode (bind a))) :
    let d := decode (bind a)
    demandLaw (bind a) l u f ∧
    (∀ s g, d.expect s g = ∫ w, g w ∂a.law) ∧
    ((observable a x ∧ (gold p).feasible d x) ↔
       (observable (bind a) x ∧ (submitted p).feasible d x)) ∧
    ((gold p).feasible d x → (gold p).value d x = (submitted p).value d x) := by
  obtain ⟨h,v⟩ := R15.pointwise p (bind a) hd x
  exact ⟨hlaw, fun _ _ => rfl, and_congr Iff.rfl h, v⟩
end Exact514
#check Exact514.result
#print axioms Exact514.result
