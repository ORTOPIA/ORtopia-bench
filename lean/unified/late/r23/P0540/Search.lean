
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

noncomputable section
namespace Audit540
open MeasureTheory
open scoped ENNReal
variable {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
abbrev Prior (X : Type) [MeasurableSpace X] := {m : Measure X // IsProbabilityMeasure m}
def reset (d : Data X Y A) (p : Prior X) := {d with prior := p.1, valid := p.2}

-- In the successor action kernel the previous triple's action is a
-- placeholder only. It and the new hidden state cannot be read.
theorem hidden (d : Data X Y A) (w : Path X Y A) (n : ℕ) (x x' : X) (a a' : A) (y : Y) :
    history d (Function.update w (n+1) (x,y,a)) (n+1) =
    history d (Function.update w (n+1) (x',y,a')) (n+1) := by
  unfold history
  simp only [show ∀ b : X × Y × A, Function.update w (n+1) b 0 = w 0 by intro b; simp [Function.update]]
  congr 2
  funext i
  have hi := Nat.ne_of_lt i.isLt
  by_cases he : i.val+1 = n+1 <;> simp [Function.update,hi,he]

def value (d : Data X Y A) (J : Data X Y A → Measure (Path X Y A) → ℝ≥0∞) :=
  sInf {v | ∃ p L, induced d p L ∧ J d L = v}
def simultaneous (d : Data X Y A) (p : Policy X Y A)
    (J : Data X Y A → Measure (Path X Y A) → ℝ≥0∞) :=
  ∀ m : Prior X, ∃ L, induced (reset d m) p L ∧ J (reset d m) L = value (reset d m) J

theorem allPolicies (d : Data X Y A) :
    value d raw = value d decomposed := by
  unfold value
  simp_rw [undiscounted]

theorem universal (d : Data X Y A) (p : Policy X Y A) :
    simultaneous d p raw ↔ simultaneous d p decomposed := by
  unfold simultaneous
  simp_rw [allPolicies,undiscounted]

-- Compute each finite history of posterior beliefs in chronological order.
-- H0 and H are parameters here; this lemma does not assume that a
-- filter is an arbitrary history or that any pair is a correct posterior.
abbrev BH (X A : Type) [MeasurableSpace X] (n : ℕ) := Prior X × (Fin n → A × Prior X)
def rebuild (init : Prior X → Y → Prior X) (step : Prior X → A → Y → Prior X)
    (m : Prior X) (y : Y) (r : ℕ → A × Y) : ℕ → Prior X
  | 0 => init m y
  | n+1 => step (rebuild init step m y r n) (r n).1 (r n).2

theorem usesPrefix (init : Prior X → Y → Prior X) (step : Prior X → A → Y → Prior X)
    (m : Prior X) (y : Y) (r s : ℕ → A × Y) (n : ℕ)
    (h : ∀ i < n, r i = s i) :
    rebuild init step m y r n = rebuild init step m y s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rebuild,rebuild,h n (Nat.lt_succ_self n),ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
#print axioms hidden
#print axioms allPolicies
#print axioms universal
#print axioms usesPrefix
end Audit540
end