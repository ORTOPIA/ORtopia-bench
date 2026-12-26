import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue
noncomputable section
namespace Audit540
open MeasureTheory
open scoped ENNReal
variable {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
structure Kernel (U V : Type) [MeasurableSpace U] [MeasurableSpace V] where
  atPoint : U → Measure V
  prob : ∀ h, IsProbabilityMeasure (atPoint h)
  regular : ∀ S : Set V, MeasurableSet S → Measurable (fun h => atPoint h S)
structure Data (X Y A : Type) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] where
  prior : Measure X
  valid : IsProbabilityMeasure prior
  first : Kernel X Y
  transition : Kernel (X × A) X
  signal : Kernel (A × X) Y
  price : X × A → ℝ≥0∞
  costMeas : Measurable price
abbrev Hist (X Y A : Type) [MeasurableSpace X] (n : ℕ) :=
  {m : Measure X // IsProbabilityMeasure m} × Y × (Fin n → A × Y)
abbrev Policy (X Y A : Type) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] :=
  (n : ℕ) → Kernel (Hist X Y A n) A
abbrev Path (X Y A : Type) := ℕ → X × Y × A
def history (d : Data X Y A) (w : Path X Y A) (n : ℕ) : Hist X Y A n :=
  (⟨d.prior,d.valid⟩,(w 0).2.1,fun i => ((w i.val).2.2,(w (i.val+1)).2.1))
def firstCost (d : Data X Y A) (p : Policy X Y A) (f : X × Y × A → ℝ≥0∞) :=
  ∫⁻ x, ∫⁻ y, ∫⁻ a, f (x,y,a) ∂(p 0).atPoint (⟨d.prior,d.valid⟩,y,Fin.elim0) ∂d.first.atPoint x ∂d.prior
def nextCost (d : Data X Y A) (p : Policy X Y A) (w : Path X Y A) (n : ℕ)
    (f : X × Y × A → ℝ≥0∞) :=
  let old := w n
  ∫⁻ x, ∫⁻ y, ∫⁻ a, f (x,y,a) ∂(p (n+1)).atPoint
    (history d (Function.update w (n+1) (x,y,old.2.2)) (n+1))
    ∂d.signal.atPoint (old.2.2,x) ∂d.transition.atPoint (old.1,old.2.2)
def induced (d : Data X Y A) (p : Policy X Y A) (L : Measure (Path X Y A)) :=
  IsProbabilityMeasure L ∧
  (∀ f : X × Y × A → ℝ≥0∞, Measurable f →
    (∫⁻ w, f (w 0) ∂L) = firstCost d p f) ∧
  (∀ n : ℕ, ∀ g : (Fin (n+1) → X × Y × A) → ℝ≥0∞, Measurable g →
    ∀ f : X × Y × A → ℝ≥0∞, Measurable f →
    (∫⁻ w, g (fun i => w i.val) * f (w (n+1)) ∂L) =
    ∫⁻ w, g (fun i => w i.val) * nextCost d p w n f ∂L)
def stage (d : Data X Y A) (n : ℕ) (w : Path X Y A) :=
  d.price ((w n).1,(w n).2.2)
def raw (d : Data X Y A) (L : Measure (Path X Y A)) :=
  ∫⁻ w, ∑' n, stage d n w ∂L
def decomposed (d : Data X Y A) (L : Measure (Path X Y A)) :=
  ∑' n, ∫⁻ w, stage d n w ∂L
theorem undiscounted (d : Data X Y A) (L : Measure (Path X Y A)) :
    raw d L = decomposed d L := by
  have hm : ∀ n, Measurable (stage d n) := by
    intro n
    exact d.costMeas.comp ((measurable_pi_apply n).fst.prod_mk (measurable_pi_apply n).snd.snd)
  exact lintegral_tsum (fun n => (hm n).aemeasurable)
theorem policyValue (d : Data X Y A) (p : Policy X Y A) :
    {v | ∃ L, induced d p L ∧ raw d L = v} =
    {v | ∃ L, induced d p L ∧ decomposed d L = v} := by
  simp_rw [undiscounted]
#print axioms undiscounted
#print axioms policyValue
end Audit540
end
