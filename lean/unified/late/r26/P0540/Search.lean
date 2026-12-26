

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
noncomputable section
namespace Audit540
open MeasureTheory Filter
open scoped ENNReal
variable {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
abbrev Separate (X Y A : Type) [MeasurableSpace X] (n : ℕ) :=
  (Prior X × Y) × (Fin n → A) × (Fin n → Y)
abbrev Reference (X Y A : Type) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] :=
  (n : ℕ) → Kernel (Separate X Y A n) A
variable {n : ℕ}
def splitHistory (h : Hist X Y A n) : Separate X Y A n :=
  ((h.1,h.2.1),fun i => (h.2.2 i).1,fun i => (h.2.2 i).2)
def meld (s : Separate X Y A n) : Hist X Y A n :=
  (s.1.1,s.1.2,fun i => (s.2.1 i,s.2.2 i))
theorem historyIso :
    Measurable (@splitHistory X Y A _ n) ∧ Measurable (@meld X Y A _ n) ∧
    Function.LeftInverse (@meld X Y A _ n) splitHistory ∧
    Function.LeftInverse (@splitHistory X Y A _ n) meld := by
  refine ⟨?_,?_,fun _ => rfl,fun _ => rfl⟩
  · exact (measurable_fst.prod_mk measurable_snd.fst).prod_mk
      ((measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_snd.snd).fst).prod_mk
       (measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_snd.snd).snd))
  · exact measurable_fst.fst.prod_mk (measurable_fst.snd.prod_mk
      (measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_snd.fst).prod_mk
        ((measurable_pi_apply i).comp measurable_snd.snd)))
def pull {U V : Type} [MeasurableSpace U] [MeasurableSpace V] (f : U → V)
    (hf : Measurable f) (k : Kernel V A) : Kernel U A where
  atPoint h := k.atPoint (f h)
  prob h := k.prob _
  regular S hs := (k.regular S hs).comp hf

def toPaper (p : Reference X Y A) : Policy X Y A :=
  fun n => pull splitHistory historyIso.1 (p n)
def fromPaper (p : Policy X Y A) : Reference X Y A :=
  fun n => pull meld historyIso.2.1 (p n)
theorem bijection :
    Function.LeftInverse (@fromPaper X Y A _ _ _) toPaper ∧
    Function.LeftInverse (@toPaper X Y A _ _ _) fromPaper :=
  ⟨fun _ => rfl,fun _ => rfl⟩
def separateHistory (d : Data X Y A) (w : Path X Y A) (n : ℕ) : Separate X Y A n :=
  ((⟨d.prior,d.valid⟩,(w 0).2.1),fun i => (w i.val).2.2,fun i => (w (i.val+1)).2.1)
theorem observedKernel (d : Data X Y A) (p : Reference X Y A) (w : Path X Y A) (n : ℕ) :
    (toPaper p n).atPoint (history d w n) =
      (p n).atPoint (separateHistory d w n) := rfl

-- Preserve the SAME policy across all priors, not a fresh policy for each prior.
theorem ruleGraph (d : Data X Y A)
    (G : Prior X → Measure (Path X Y A) → ℝ≥0∞ → Prop) :
    (∃ p : Reference X Y A, ∀ m L c, G m L c ↔
      induced (reset d m) (toPaper p) L ∧ raw (reset d m) L = c) ↔
    (∃ p : Policy X Y A, ∀ m L c, G m L c ↔
      induced (reset d m) p L ∧ decomposed (reset d m) L = c) := by
  simp_rw [undiscounted]
  constructor
  · rintro ⟨p,h⟩; exact ⟨toPaper p,h⟩
  · rintro ⟨p,h⟩; exact ⟨fromPaper p,h⟩

def finite (d : Data X Y A) (L : Measure (Path X Y A)) (N : ℕ) :=
  ∑ n in Finset.range N, ∫⁻ w, stage d n w ∂L
theorem noTailDropped (d : Data X Y A) (L : Measure (Path X Y A)) :
    Tendsto (finite d L) atTop (nhds (raw d L)) := by
  rw [undiscounted,decomposed,ENNReal.tsum_eq_iSup_nat]
  apply tendsto_atTop_iSup
  exact monotone_nat_of_le_succ fun n => by
    unfold finite
    rw [Finset.sum_range_succ]
    exact le_add_right le_rfl

abbrev BeliefRule (X A : Type) [MeasurableSpace X] [MeasurableSpace A] :=
  (n : ℕ) → Kernel (BH X A n) A
structure Filters (X Y A : Type) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] where
  init : Prior X × Y → Prior X
  step : Prior X × A × Y → Prior X
  m0 : Measurable init
  m1 : Measurable step

def posterior (f : Filters X Y A) (n : ℕ) (h : Hist X Y A n) (j : ℕ) (hj : j ≤ n) : Prior X :=
  match j with
  | 0 => f.init (h.1,h.2.1)
  | i+1 => f.step (posterior f n h i (Nat.le_of_succ_le hj),h.2.2 ⟨i,hj⟩)
theorem posteriorMeas (f : Filters X Y A) (n j : ℕ) (hj : j ≤ n) :
    Measurable (fun h : Hist X Y A n => posterior f n h j hj) := by
  induction j with
  | zero => exact f.m0.comp (measurable_fst.prod_mk measurable_snd.fst)
  | succ j ih =>
    simp only [posterior]
    exact f.m1.comp ((ih (Nat.le_of_succ_le hj)).prod_mk
      ((measurable_pi_apply (⟨j,hj⟩ : Fin n)).comp measurable_snd.snd))
def rebuildAll (f : Filters X Y A) (n : ℕ) (h : Hist X Y A n) : BH X A n :=
  (posterior f n h 0 (Nat.zero_le _),fun i => ((h.2.2 i).1,posterior f n h (i.val+1) i.isLt))
theorem rebuildMeas (f : Filters X Y A) (n : ℕ) : Measurable (rebuildAll f n) := by
  exact (posteriorMeas f n 0 _).prod_mk (measurable_pi_lambda _ fun i =>
    (((measurable_pi_apply i).comp measurable_snd.snd).fst.prod_mk (posteriorMeas f n _ i.isLt)))
def implement (f : Filters X Y A) (p : BeliefRule X A) : Policy X Y A :=
  fun n => pull (rebuildAll f n) (rebuildMeas f n) (p n)
theorem everyHistory (f : Filters X Y A) (p : BeliefRule X A) (n : ℕ) (h : Hist X Y A n) :
    (implement f p n).atPoint h = (p n).atPoint (rebuildAll f n h) := rfl
#print axioms historyIso
#print axioms bijection
#print axioms observedKernel
#print axioms ruleGraph
#print axioms noTailDropped
#print axioms posteriorMeas
#print axioms rebuildMeas
#print axioms everyHistory
end Audit540
end
noncomputable section
namespace Audit540
open MeasureTheory Set Filter
open scoped ENNReal
variable {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
-- Original policy takes separate observation and action arrays. Write its
-- successor kernel using the fresh signal directly, without replacing any
-- coordinate of the sample path with an artificial triple.
def visible26 (d : Data X Y A) (w : Path X Y A) (n : ℕ) (y : Y) :
    Separate X Y A (n+1) :=
  ((⟨d.prior,d.valid⟩,(w 0).2.1), fun i => (w i.val).2.2,
    fun i => if i.val = n then y else (w (i.val+1)).2.1)
theorem actual26 (d : Data X Y A) (w : Path X Y A) (n : ℕ) (x : X) (y : Y) (a : A) :
    splitHistory (history d (Function.update w (n+1) (x,y,a)) (n+1)) =
      visible26 d w n y := by
  unfold splitHistory history visible26
  dsimp only
  apply Prod.ext
  · simp [Function.update]
  · apply Prod.ext
    · funext i
      have h := Nat.ne_of_lt i.isLt
      simp [Function.update,h]
    · funext i
      by_cases e : i.val = n <;> simp [Function.update,e]

def next26 (d : Data X Y A) (p : Reference X Y A) (w : Path X Y A) (n : ℕ)
    (f : X × Y × A → ℝ≥0∞) :=
  ∫⁻ x, ∫⁻ y, ∫⁻ a, f (x,y,a) ∂(p (n+1)).atPoint (visible26 d w n y)
    ∂d.signal.atPoint ((w n).2.2,x) ∂d.transition.atPoint ((w n).1,(w n).2.2)
theorem transition26 (d : Data X Y A) (p : Reference X Y A)
    (w : Path X Y A) (n : ℕ) (f : X × Y × A → ℝ≥0∞) :
    nextCost d (toPaper p) w n f = next26 d p w n f := by
  simp only [nextCost,toPaper,pull,actual26,next26]
def referenceLaw26 (d : Data X Y A) (p : Reference X Y A) (L : Measure (Path X Y A)) :=
  IsProbabilityMeasure L ∧
  (∀ f : X × Y × A → ℝ≥0∞, Measurable f →
    (∫⁻ w, f (w 0) ∂L) =
      ∫⁻ x, ∫⁻ y, ∫⁻ a, f (x,y,a) ∂(p 0).atPoint
        ((⟨d.prior,d.valid⟩,y),Fin.elim0,Fin.elim0) ∂d.first.atPoint x ∂d.prior) ∧
  (∀ n : ℕ, ∀ g : (Fin (n+1) → X × Y × A) → ℝ≥0∞, Measurable g →
    ∀ f : X × Y × A → ℝ≥0∞, Measurable f →
    (∫⁻ w, g (fun i => w i.val) * f (w (n+1)) ∂L) =
    ∫⁻ w, g (fun i => w i.val) * next26 d p w n f ∂L)
theorem law26 (d : Data X Y A) (p : Reference X Y A) (L : Measure (Path X Y A)) :
    referenceLaw26 d p L ↔ induced d (toPaper p) L := by
  have he (y : Y) : splitHistory (X:=X) (Y:=Y) (A:=A) (n:=0)
      (⟨d.prior,d.valid⟩,y,Fin.elim0) = ((⟨d.prior,d.valid⟩,y),Fin.elim0,Fin.elim0) := by
    refine Prod.ext ?_ ?_
    · rfl
    · apply Prod.ext <;> funext i <;> exact Fin.elim0 i
  simp only [referenceLaw26,induced,transition26]
  simp only [firstCost,toPaper,pull,he]
theorem simultaneous26 (d : Data X Y A) (p : Reference X Y A) :
    (∀ m : Prior X, ∃ L, referenceLaw26 (reset d m) p L ∧
      raw (reset d m) L = sInf {v | ∃ q M, referenceLaw26 (reset d m) q M ∧
        raw (reset d m) M = v}) ↔ simultaneous d (toPaper p) decomposed := by
  have sets (e : Data X Y A) :
      {v | ∃ q M, referenceLaw26 e q M ∧ raw e M = v} =
      {v | ∃ q M, induced e q M ∧ raw e M = v} := by
    ext v
    constructor
    · rintro ⟨q,M,h,rfl⟩;exact ⟨toPaper q,M,(law26 _ _ _).mp h,rfl⟩
    · rintro ⟨q,M,h,rfl⟩;exact ⟨fromPaper q,M,(law26 _ _ _).mpr h,rfl⟩
  rw [← universal]
  simp only [simultaneous,value,sets]
  simp only [law26]
-- Conditional-distribution test. A regular posterior given history and
-- action can be tested against any nonnegative Borel state/action function.
-- No uniform-in-prior choice of a reverse action kernel is needed.
def disintegration26 (L : Measure (Path X Y A)) (z : ℕ → Path X Y A → Prior X) :=
  ∀ (n : ℕ) (f : X × A → ℝ≥0∞), Measurable f →
    (∫⁻ w, f ((w n).1,(w n).2.2) ∂L) =
      ∫⁻ w, ∫⁻ x, f (x,(w n).2.2) ∂(z n w).1 ∂L
theorem conditional26 (d : Data X Y A) (L : Measure (Path X Y A))
    (z : ℕ → Path X Y A → Prior X) (hz : disintegration26 L z) :
    raw d L = ∑' n, ∫⁻ w, ∫⁻ x, d.price (x,(w n).2.2) ∂(z n w).1 ∂L := by
  rw [undiscounted,decomposed]
  exact tsum_congr fun n => hz n d.price d.costMeas
#print axioms conditional26
#print axioms actual26
#print axioms transition26
#print axioms law26
#print axioms simultaneous26
end Audit540
end