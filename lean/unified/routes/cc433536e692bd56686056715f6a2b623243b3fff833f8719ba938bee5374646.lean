import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.MeasureTheory.Integral.Bochner
namespace Fleet
open WholeReference
open scoped BigOperators
variable {p : GParam}
abbrev K (p : GParam) := Fin p.nCustomer
abbrev Inventory (p : GParam) := ℝ × (K p → ℝ)
abbrev Choice (p : GParam) := ℝ × (K p → ℝ) × (K p → Nat)
abbrev Feedback (p : GParam) := Nat → Inventory p → Choice p
def box (d : GInput p) (y : Inventory p) := (y.1 ≥ 0 ∧ y.1 ≤ d.depotCapacity) ∧
  ∀ i, y.2 i ≥ 0 ∧ y.2 i ≤ d.capacity i
def valid (d : GInput p) (y : Inventory p) (a : Choice p) :=
  a.1 ≥ 0 ∧ a.1 + ∑ i, a.2.1 i ≤ y.1 ∧ (∑ i, a.2.2 i) ≤ d.fleet ∧
    ∀ i, a.2.1 i ≥ 0 ∧ y.2 i + a.2.1 i ≤ d.capacity i ∧ a.2.1 i ≤ d.truckCapacity * (a.2.2 i:ℝ)
def admissible (d : GInput p) (f : Feedback p) := ∀ n y, (box d y → valid d y (f n y)) ∧
  (¬box d y → (f n y).1=0 ∧ ∀ i,(f n y).2.1 i=0 ∧ (f n y).2.2 i=0)
def post (y : Inventory p) (a : Choice p) : Inventory p :=
  (y.1 - (a.1+∑ i, a.2.1 i),fun i => y.2 i+a.2.1 i)
def advance (d : GInput p) (w : p.Omega) (n : Nat) (s : Inventory p) : Inventory p :=
  (min d.depotCapacity (s.1+d.production w n),fun i => max 0 (s.2 i-d.demand w n i))
def path (d : GInput p) (f : Feedback p) (w : p.Omega) (n : Nat) : Inventory p :=
  Nat.rec (motive:=fun _ => Inventory p) (d.initialDepot,d.initialStock)
    (fun t y => advance d w t (post y (f t y))) n
def observed (d : GInput p) (f : Feedback p) : GPlan p :=
  ⟨fun w t => (path d f w t).1,fun w t => (f t (path d f w t)).1,fun w t => (path d f w t).2,
    fun w t => (f t (path d f w t)).2.1,fun w t => (f t (path d f w t)).2.2⟩
def cost (d : GInput p) (f : Feedback p) (w : p.Omega) (n : Nat) :=
  let y := path d f w n
  let a := f n y
  let s := post y a
  let z := advance d w n s
  ((∑ i, (d.fixedCost+2*d.distanceCost*d.distance i)*(a.2.2 i : ℝ))-d.salePrice*a.1) +
    ((d.supplierHolding*z.1-d.salePrice*max 0 (s.1+d.production w n-d.depotCapacity)) +
      ∑ i,(d.customerHolding*z.2 i + d.lostPenalty*max 0 (d.demand w n i-s.2 i)))
def cumulative (d : GInput p) (f : Feedback p) (T : Nat) (w : p.Omega) := ∑ i : Fin T, cost d f w i.val
def converges (M : Nat → ℝ) (v : ℝ) := ∀ e : ℝ, e > 0 →
  ∃ m : Nat, ∀ T : Nat, T > 0 → T ≥ m → |M T / (T:ℝ) - v| < e
def quality (d : GInput p) (f : Feedback p) (v : ℝ) :=
  (∀ T, T>0 → ∃ B : ℝ, ∀ m : Nat, d.expect (fun w => min |cumulative d f T w| (m:ℝ)) ≤ B) ∧
  converges (fun T => d.expect (cumulative d f T)) v
theorem frozen (d : GInput p) (f : Feedback p) (v : ℝ) :
    ((submitted p).feasible d (f,v) ↔ admissible d f ∧ quality d f v) ∧
    (submitted p).observe d (f,v) = observed d f := by
  exact ⟨Iff.rfl,rfl⟩

def stock (x : GPlan p) (w : p.Omega) (n : Nat) : Inventory p := (x.depot w n,x.stock w n)
def choice (x : GPlan p) (w : p.Omega) (n : Nat) : Choice p := (x.sell w n,x.ship w n,x.trucks w n)
def rule (x : GPlan p) (n : Nat) (y : Inventory p) : Choice p :=
  if h : ∃ w, stock x w n = y then choice x (Classical.choose h) n else (0,fun _ => 0,fun _ => 0)
variable {d : GInput p} {x : GPlan p} {f : Feedback p}
theorem acted (hx : (gold p).feasible d x) (w : p.Omega) (n : Nat) :
    rule x n (stock x w n) = choice x w n := by
  have h : ∃ v, stock x v n = stock x w n := ⟨w,rfl⟩
  rw [rule,dif_pos h]
  have same := Classical.choose_spec h
  have eq := hx.2.2.2.2.1 _ _ n ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩
  exact Prod.ext eq.1 (Prod.ext eq.2.1 eq.2.2)

theorem inside (hd : (gold p).accepts d) (hx : (gold p).feasible d x)
    (w : p.Omega) (n : Nat) : box d (stock x w n) := by
  induction n with
  | zero =>
    unfold stock box
    dsimp only
    rw [(hx.1 w).1]
    refine ⟨⟨hd.2.1.1,hd.2.1.2.1⟩,?_⟩
    intro i
    rw [(hx.1 w).2 i]
    exact ⟨(hd.2.2.1 i).1,(hd.2.2.1 i).2.1⟩
  | succ n ih =>
    have cap := hd.2.1.1.trans hd.2.1.2.1
    have supply := hd.2.2.2 w n
    have day := hx.2.2.2.1 w n
    unfold stock box
    dsimp only
    rw [day.1]
    refine ⟨⟨le_min (add_nonneg (sub_nonneg.mpr (hx.2.1 w n).2.1) supply.1) cap,min_le_right _ _⟩,?_⟩
    intro i
    rw [day.2 i]
    exact ⟨le_max_right _ _,max_le ((sub_le_self _ (supply.2 i)).trans (hx.2.2.1 w n i).2.2)
      ((hd.2.2.1 i).1.trans (hd.2.2.1 i).2.1)⟩

theorem usable (hd : (gold p).accepts d) (hx : (gold p).feasible d x) :
    admissible d (rule x) := by
  intro n y
  unfold rule
  split
  next h =>
    generalize hw : Classical.choose h = w
    have e := Classical.choose_spec h
    rw [hw] at e
    rw [← e]
    have a := hx.2.1 w n
    have b := hx.2.2.1 w n
    exact ⟨fun _ => ⟨a.1,a.2.1,a.2.2,fun i => ⟨(b i).1,(b i).2.2,(b i).2.1⟩⟩,
       fun hbad => False.elim (hbad (inside hd hx _ _))⟩
  next h =>
    constructor
    · intro b
      simp [valid,b.1.1,fun i => (b.2 i).2]
    · simp

theorem returns (hx : (gold p).feasible d x) :
    observed d (rule x) = x := by
  have e : ∀ w n, path d (rule x) w n = stock x w n := by
    intro w n
    induction n with
    | zero => exact Prod.ext (hx.1 w).1.symm (funext (hx.1 w).2).symm
    | succ n ih =>
      change advance d w n (post (path d (rule x) w n) (rule x n (path d (rule x) w n))) = _
      rw [ih,acted hx]
      apply Prod.ext
      · exact (min_comm _ _).trans (hx.2.2.2.1 w n).1.symm
      · exact funext fun i => (max_comm _ _).trans ((hx.2.2.2.1 w n).2 i).symm
  simp only [observed,e,acted hx]
  rfl

theorem within (hd : (gold p).accepts d) (hf : admissible d f)
    (w : p.Omega) (n : Nat) : box d (path d f w n) := by
  induction n with
  | zero => exact ⟨⟨hd.2.1.1,hd.2.1.2.1⟩,fun i => ⟨(hd.2.2.1 i).1,(hd.2.2.1 i).2.1⟩⟩
  | succ n ih =>
    have a := (hf n _).1 ih
    have supply := hd.2.2.2 w n
    change box d (advance d w n (post (path d f w n) (f n (path d f w n))))
    exact ⟨⟨le_min (hd.2.1.1.trans hd.2.1.2.1) (add_nonneg (sub_nonneg.mpr a.2.1) supply.1),
      min_le_left _ _⟩,fun i => ⟨le_max_left _ _,max_le ((hd.2.2.1 i).1.trans (hd.2.2.1 i).2.1)
        ((sub_le_self _ (supply.2 i)).trans (a.2.2.2 i).2.1)⟩⟩

def daily (d : GInput p) (x : GPlan p) (w : p.Omega) (t : Nat) :=
  (-d.salePrice*x.sell w t+∑ i,(x.trucks w t i:ℝ)*(d.fixedCost+2*d.distanceCost*d.distance i)) -
    d.salePrice*max (x.depot w t-(x.sell w t+∑ i,x.ship w t i)+d.production w t-d.depotCapacity) 0 +
    d.supplierHolding*x.depot w (t+1) +
    ∑ i,(d.customerHolding*x.stock w (t+1) i+
      d.lostPenalty*max (-((x.stock w t i+x.ship w t i)-d.demand w t i)) 0)
def means (d : GInput p) (x : GPlan p) (t : Nat) := d.expect (fun w => daily d x w t)
theorem agrees (d : GInput p) (f : Feedback p) (w : p.Omega) (t : Nat) :
    cost d f w t = daily d (observed d f) w t := by
  have e : path d f w (t+1) = advance d w t (post (path d f w t) (f t (path d f w t))) := rfl
  simp only [daily,cost,observed,e,advance,post,neg_sub,max_comm]
  have swap : ∀ a : K p → Nat, (∑ i,(d.fixedCost+2*d.distanceCost*d.distance i)*(a i:ℝ)) =
      ∑ i,(a i:ℝ)*(d.fixedCost+2*d.distanceCost*d.distance i) := fun a => Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [swap]
  ring
theorem decode (hd : (gold p).accepts d) (hf : admissible d f)
    (hl : d.hasAverageLimit (means d (observed d f))) : (gold p).feasible d (observed d f) := by
  have a := fun w n => (hf n _).1 (within hd hf w n)
  refine ⟨fun w => ⟨rfl,fun i => rfl⟩,fun w n => ⟨(a w n).1,(a w n).2.1,(a w n).2.2.1⟩,
    fun w n i => ⟨(a w n).2.2.2 i |>.1,((a w n).2.2.2 i).2.2,((a w n).2.2.2 i).2.1⟩,
    fun w n => ⟨min_comm _ _,fun i => max_comm _ _⟩,?_,hl⟩
  intro w z n eq
  have e : path d f w n = path d f z n := Prod.ext eq.1 eq.2
  simp only [observed,e,and_self]

/-- The public interface exposes arbitrary functions. Specify ordinary
    positive linear expectation and an ordinary finite Cesàro limit, then
    construct a concrete interpretation below. -/
def series (a : Nat → ℝ) (T : Nat) := ∑ i : Fin T, a i.val
def operators (d : GInput p) :=
  (∀ u v : p.Omega → ℝ, (∀ w,u w ≤ v w) → d.expect u ≤ d.expect v) ∧
  (∀ (T : Nat) (u : Fin T → p.Omega → ℝ), d.expect (fun w => ∑ i,u i w) = ∑ i, d.expect (u i)) ∧
  (∀ a, d.hasAverageLimit a ↔ ∃ v, converges (series a) v) ∧
  (∀ a v, converges (series a) v → d.averageLimit a = v)
theorem cumulativeMean (op : operators d) (f : Feedback p) (T : Nat) :
    d.expect (cumulative d f T) = series (means d (observed d f)) T := by
  unfold cumulative series
  simp only [agrees]
  exact op.2.1 T (fun i w => daily d (observed d f) w i.val)
theorem eqCost (op : operators d) (f : Feedback p) (v : ℝ) :
    quality d f v ↔ d.hasAverageLimit (means d (observed d f)) ∧
      d.averageLimit (means d (observed d f)) = v := by
  have same : (fun T => d.expect (cumulative d f T)) = series (means d (observed d f)) :=
    funext (cumulativeMean op f)
  unfold quality
  rw [same,op.2.2.1]
  constructor
  · exact fun h => ⟨⟨v,h.2⟩,op.2.2.2 _ _ h.2⟩
  · rintro ⟨⟨u,hu⟩,e⟩
    refine ⟨?_,?_⟩
    · intro T _
      exact ⟨d.expect (fun w => |cumulative d f T w|),fun m => op.1 _ _ (fun _ => min_le_left _ _)⟩
    · rwa [← e,op.2.2.2 _ _ hu]

theorem recover (hd : (gold p).accepts d) (op : operators d) (hx : (gold p).feasible d x) :
    ∃ u, (submitted p).feasible d u ∧ (submitted p).observe d u = (gold p).observe d x ∧
      (submitted p).value d u = (gold p).value d x := by
  refine ⟨(rule x,(gold p).value d x),?_,returns hx,rfl⟩
  rw [(frozen d _ _).1,eqCost op,returns hx]
  exact ⟨usable hd hx,hx.2.2.2.2.2,rfl⟩
theorem reproduce (hd : (gold p).accepts d) (op : operators d) (u : (submitted p).Raw d)
    (hu : (submitted p).feasible d u) :
    ∃ x, (gold p).feasible d x ∧ (gold p).observe d x = (submitted p).observe d u ∧
      (gold p).value d x = (submitted p).value d u := by
  rcases u with ⟨f,v⟩
  rw [(frozen d f v).1,eqCost op] at hu
  exact ⟨observed d f,decode hd hu.1 hu.2.1,rfl,hu.2.2⟩

theorem unique {M : Nat → ℝ} {u v : ℝ} (hu : converges M u) (hv : converges M v) :
    u = v := by
  by_contra h
  have e : 0 < |u-v|/2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
  obtain ⟨m,hm⟩ := hu _ e
  obtain ⟨n,hn⟩ := hv _ e
  have a := abs_lt.mp (hm (m+n+1) (by omega) (by omega))
  have b := abs_lt.mp (hn (m+n+1) (by omega) (by omega))
  have bad : |u-v| < |u-v| := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact lt_irrefl _ bad

def finite (d : GInput p) {N : Nat} (world : Fin N → p.Omega) (mass : Fin N → ℝ) : GInput p :=
  {d with expect := fun f => ∑ j, mass j*f (world j)
          hasAverageLimit := fun a => ∃ v, converges (series a) v
          averageLimit := fun a => if h : ∃ v, converges (series a) v then Classical.choose h else 0}
theorem realized (d : GInput p) {N : Nat} (w : Fin N → p.Omega) (m : Fin N → ℝ)
    (hm : ∀ j, 0 ≤ m j) : operators (finite d w m) := by
  refine ⟨?_,?_,fun _ => Iff.rfl,?_⟩
  · intro u v h
    dsimp only [finite]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h (w j)) (hm j))
  · intro T u
    simp only [finite,Finset.mul_sum]
    rw [Finset.sum_comm]
  · intro a v hv
    dsimp only [finite]
    have g : ∃ u, converges (series a) u := ⟨v,hv⟩
    rw [dif_pos g]
    exact unique (Classical.choose_spec g) hv
section Expectations
open MeasureTheory
open scoped ENNReal
variable [MeasurableSpace p.Omega]
/-- No finiteness of the sample space, nor boundedness of individual
    demands or costs, is imposed in the measure-theoretic version. -/
def probabilistic (d : GInput p) (μ : Measure p.Omega) : GInput p :=
  { d with expect := fun f => ∫ w, f w ∂μ
           hasAverageLimit := fun a => ∃ v, converges (series a) v
           averageLimit := fun a => if h : ∃ v, converges (series a) v then Classical.choose h else 0 }
variable {μ : Measure p.Omega} [IsProbabilityMeasure μ]
theorem truncate (a : p.Omega → ℝ) (ha : Measurable a) :
    (∃ B : ℝ, ∀ m : Nat, (∫ w, min |a w| (m:ℝ) ∂μ) ≤ B) ↔ Integrable a μ := by
  constructor
  · rintro ⟨B,h⟩
    let F := fun m : Nat => fun w => ENNReal.ofReal (min |a w| (m:ℝ))
    have meas : ∀ m, Measurable (F m) := fun m => ((continuous_abs.measurable.comp ha).min measurable_const).ennreal_ofReal
    have mono : Monotone F := fun i j h w => ENNReal.ofReal_le_ofReal
      (min_le_min_left _ (Nat.cast_le.mpr h))
    have same : ∀ w, ENNReal.ofReal ‖a w‖ = ⨆ m, F m w := by
      intro w
      rw [Real.norm_eq_abs]
      apply le_antisymm
      · obtain ⟨m,hm⟩ := exists_nat_gt |a w|
        exact le_iSup_of_le m (by simp [F,min_eq_left hm.le])
      · exact iSup_le (fun m => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    refine ⟨ha.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [same]
    rw [lintegral_iSup meas mono]
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r:=B))
    apply iSup_le
    intro m
    have int : Integrable (fun w => min |a w| (m:ℝ)) μ := by
      have hyp : Measurable (fun w => min |a w| (m:ℝ)) :=
        (continuous_abs.measurable.comp ha).min measurable_const
      refine (integrable_const (m:ℝ)).mono' hyp.aestronglyMeasurable ?_
      filter_upwards with w
      change ‖min |a w| (m:ℝ)‖ ≤ (m:ℝ)
      simp only [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ min |a w| (m:ℝ) from le_min (abs_nonneg _) (Nat.cast_nonneg _))]
      exact min_le_right |a w| (m:ℝ)
    have nn : 0 ≤ᵐ[μ] (fun w => min |a w| (m:ℝ)) :=
      Filter.eventually_of_forall (fun _ => le_min (abs_nonneg _) (Nat.cast_nonneg _))
    dsimp only [F]
    rw [← ofReal_integral_eq_lintegral_ofReal int nn]
    exact ENNReal.ofReal_le_ofReal (h m)
  · intro h
    exact ⟨∫ w, |a w| ∂μ,fun m => integral_mono (h.abs.inf (integrable_const (m:ℝ))) h.abs
      (fun _ => min_le_left _ _)⟩

def finiteMean (μ : Measure p.Omega) (d : GInput p) (x : GPlan p) :=
  ∀ t, Integrable (fun w => daily d x w t) μ
theorem finitePrefix (μ : Measure p.Omega) (d : GInput p) (f : Feedback p) :
    (∀ T, T>0 → Integrable (cumulative d f T) μ) ↔ finiteMean μ d (observed d f) := by
  constructor
  · intro h t
    have all : ∀ m, Integrable (cumulative d f m) μ := by
      intro m
      cases m with
      | zero => unfold cumulative; simp
      | succ m => exact h _ (Nat.succ_pos _)
    have eq : (fun w => daily d (observed d f) w t) =
        cumulative d f (t+1) - cumulative d f t := by
      funext w
      simp only [Pi.sub_apply,cumulative,Fin.sum_univ_castSucc,Fin.coe_castSucc,Fin.val_last,
        add_sub_cancel_left,agrees]
    rw [eq]
    exact (all _).sub (all _)
  · intro h T _
    unfold cumulative
    simp only [agrees]
    exact integrable_finset_sum Finset.univ (f:=fun i : Fin T => fun w => daily d (observed d f) w i.val) (fun i _ => h i.val)

theorem identity (μ : Measure p.Omega) (d : GInput p) (f : Feedback p)
    (h : finiteMean μ d (observed d f)) (T : Nat) :
    (∫ w, cumulative d f T w ∂μ) = series (means (probabilistic d μ) (observed d f)) T := by
  simp only [cumulative,agrees]
  exact integral_finset_sum Finset.univ (f:=fun i : Fin T => fun w => daily d (observed d f) w i.val)
    (fun i _ => h i.val)

theorem trueMeans (μ : Measure p.Omega) [IsProbabilityMeasure μ] (d : GInput p) (f : Feedback p)
    (meas : ∀ T, Measurable (cumulative d f T)) (v : ℝ) :
    quality (probabilistic d μ) f v ↔ finiteMean μ d (observed d f) ∧
      (probabilistic d μ).hasAverageLimit (means (probabilistic d μ) (observed d f)) ∧
      (probabilistic d μ).averageLimit (means (probabilistic d μ) (observed d f)) = v := by
  let M := series (means (probabilistic d μ) (observed d f))
  change ((∀ T, T>0 → ∃ B : ℝ, ∀ m : Nat, (∫ w,min |cumulative d f T w| (m:ℝ) ∂μ) ≤ B) ∧
    converges (fun T => ∫ w,cumulative d f T w ∂μ) v) ↔
      finiteMean μ d (observed d f) ∧ (∃ u, converges M u) ∧
        (if h : ∃ u, converges M u then Classical.choose h else 0) = v
  simp_rw [fun T => truncate (μ:=μ) (cumulative d f T) (meas T)]
  rw [finitePrefix]
  constructor
  · rintro ⟨h,conv⟩
    have e := funext (identity μ d f h)
    rw [e] at conv
    have ex : ∃ u, converges M u := ⟨v,conv⟩
    exact ⟨h,ex,(dif_pos ex).trans (unique (Classical.choose_spec ex) conv)⟩
  · rintro ⟨h,ex,hv⟩
    rw [dif_pos ex] at hv
    rw [funext (identity μ d f h),← hv]
    exact ⟨h,Classical.choose_spec ex⟩
/-- The joint production and demand vector for a single day has countable
    support, as required in the original specification. Successive days can
    have an arbitrary joint law; the argument does not need independence. -/
structure Discrete {W : Type} [MeasurableSpace W] {A : Type} [MeasurableSpace A] (f : W → A) : Prop where
  meas : Measurable f
  count : (Set.range f).Countable
theorem Discrete.apply {W : Type} [MeasurableSpace W] {A B : Type} [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] {h : W → A} (hh : Discrete h) (g : A → B) :
    Discrete (fun w => g (h w)) := by
  letI : Countable (Set.range h) := hh.count.to_subtype
  have mh : Measurable (fun w => (⟨h w,Set.mem_range_self w⟩ : Set.range h)) :=
    hh.meas.subtype_mk
  refine ⟨(measurable_of_countable (fun a : Set.range h => g a.val)).comp mh,?_⟩
  exact (hh.count.image g).mono (by rintro b ⟨w,rfl⟩; exact ⟨_,Set.mem_range_self _,rfl⟩)
theorem Discrete.pair {W : Type} [MeasurableSpace W] {A B : Type} [MeasurableSpace A]
    [MeasurableSpace B] {h : W → A} {g : W → B} (hh : Discrete h) (hg : Discrete g) :
    Discrete (fun w => (h w,g w)) :=
  ⟨hh.meas.prod_mk hg.meas,(hh.count.prod hg.count).mono
    (by rintro _ ⟨w,rfl⟩; exact ⟨Set.mem_range_self w,Set.mem_range_self w⟩)⟩
def joint (d : GInput p) (n : Nat) (w : p.Omega) : Inventory p := (d.production w n,d.demand w n)
theorem simpleState (hd : ∀ n,Discrete (joint d n)) (f : Feedback p) (n : Nat) :
    Discrete (fun w => path d f w n) := by
  induction n with
  | zero =>
    exact ⟨measurable_const,(Set.countable_singleton (d.initialDepot,d.initialStock)).mono
      (by rintro _ ⟨w,rfl⟩; exact rfl)⟩
  | succ n ih =>
    exact (ih.pair (hd n)).apply (fun z =>
      let a := post z.1 (f n z.1)
      (min d.depotCapacity (a.1+z.2.1),fun i => max 0 (a.2 i-z.2.2 i)))
theorem simpleCost (hd : ∀ n,Discrete (joint d n)) (f : Feedback p) (n : Nat) :
    Discrete (fun w => cost d f w n) := by
  exact ((simpleState hd f n).pair (hd n)).apply (fun z =>
    let a := f n z.1
    let s := post z.1 a
    ((∑ i,(d.fixedCost+2*d.distanceCost*d.distance i)*(a.2.2 i:ℝ))-d.salePrice*a.1) +
    ((d.supplierHolding*min d.depotCapacity (s.1+z.2.1)-d.salePrice*max 0 (s.1+z.2.1-d.depotCapacity))+
      ∑ i,(d.customerHolding*max 0 (s.2 i-z.2.2 i)+d.lostPenalty*max 0 (z.2.2 i-s.2 i))))
theorem measurablePrefix (hd : ∀ n,Discrete (joint d n)) (f : Feedback p) (T : Nat) :
    Measurable (cumulative d f T) := by
  induction T with
  | zero =>
    unfold cumulative
    simp
  | succ T ih =>
    have eq : cumulative d f (T+1) = fun w => cumulative d f T w + cost d f w T := by
      funext w
      simp only [cumulative,Fin.sum_univ_castSucc,Fin.coe_castSucc,Fin.val_last]
    exact eq.symm ▸ ih.add (simpleCost hd f T).meas

/-- Direct transfer of the frozen submission for any probability law,
    including countably supported marginals on infinite histories.
    The reference side requires only actual finite-horizon costs to be
    integrable, not arbitrary path functions. -/
theorem distribution (d : GInput p) (μ : Measure p.Omega) [IsProbabilityMeasure μ]
    (hd : (gold p).accepts (probabilistic d μ)) (declared : ∀ n, Discrete (joint d n)) :
    let b := probabilistic d μ
    (∀ x, (gold p).feasible b x → finiteMean μ b x → ∃ u, (submitted p).feasible b u ∧
      (submitted p).observe b u = (gold p).observe b x ∧ (submitted p).value b u = (gold p).value b x) ∧
    (∀ u, (submitted p).feasible b u → ∃ x, (gold p).feasible b x ∧ finiteMean μ b x ∧
      (gold p).observe b x = (submitted p).observe b u ∧ (gold p).value b x = (submitted p).value b u) := by
  let b := probabilistic d μ
  have criterion : ∀ f v, quality b f v ↔ finiteMean μ b (observed b f) ∧
      b.hasAverageLimit (means b (observed b f)) ∧ b.averageLimit (means b (observed b f))=v :=
    fun f => trueMeans μ d f (measurablePrefix declared f)
  constructor
  · intro x h ok
    refine ⟨(rule x,(gold p).value b x),?_,returns h,rfl⟩
    rw [(frozen _ _ _).1]
    refine ⟨usable hd h,(criterion _ _).mpr ?_⟩
    have e : observed b (rule x) = x := returns h
    rw [e]
    exact ⟨ok,h.2.2.2.2.2,rfl⟩
  · rintro ⟨f,v⟩ h
    have c := (frozen b f v).1.mp h
    obtain ⟨ok,a,e⟩ := (criterion f v).mp c.2
    exact ⟨observed b f,decode hd c.1 a,ok,rfl,e⟩

end Expectations

end Fleet
open Fleet
theorem effective {p : GParam} {d : GInput p} (hd : (gold p).accepts d) (op : operators d) :
    (∀ x, (gold p).feasible d x → ∃ u, (submitted p).feasible d u ∧
      (submitted p).observe d u = (gold p).observe d x ∧ (submitted p).value d u = (gold p).value d x) ∧
    (∀ u, (submitted p).feasible d u → ∃ x, (gold p).feasible d x ∧
      (gold p).observe d x = (submitted p).observe d u ∧ (gold p).value d x = (submitted p).value d u) :=
  ⟨fun _ hx => recover hd op hx,reproduce hd op⟩
end
#print axioms Fleet.frozen
#print axioms Fleet.acted
#print axioms Fleet.returns
#print axioms Fleet.agrees
#print axioms Fleet.decode
#print axioms Fleet.realized
#print axioms Fleet.truncate
#print axioms Fleet.finitePrefix
#print axioms Fleet.trueMeans
#print axioms Fleet.measurablePrefix
#print axioms Fleet.distribution
#print axioms effective

#check Fleet.frozen
#check Fleet.acted
#check Fleet.returns
#check Fleet.agrees
#check Fleet.decode
#check Fleet.realized
#check Fleet.truncate
#check Fleet.finitePrefix
#check Fleet.trueMeans
#check Fleet.measurablePrefix
#check Fleet.distribution
#check effective
