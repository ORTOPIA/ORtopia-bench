import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
set_option autoImplicit false
noncomputable section
namespace Search510
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- parameters: θb=1, θg=2, cM=1, u(c)=c, aM=-1, G(-1)=1,
-- r=σ=1, R=0, pb=pg=1/2. Both efforts have nonpositive output drift.
def effort (a : ℝ) := a = 0 ∨ a = -1
def cost (a : ℝ) := -a
def score (e a : ℝ) := e*a-cost a
def enforces (e a : ℝ) := effort a ∧ ∀ b, effort b → score e b ≤ score e a

-- observations, utility, response, profit, comparison. The public payment rule
-- acts on a restricted output history, and every effort uses its own law.
variable {Ω : Type} [MeasurableSpace Ω]
abbrev Act (Ω : Type) := Ω → ℝ → ℝ
abbrev Rule := ℝ → (ℝ → ℝ) → ℝ
def observed (Y : Act Ω) (t : ℝ) (w : Ω) (s : ℝ) :=
  if 0 ≤ s ∧ s ≤ t then Y w s else 0
def wage (Y : Act Ω) (c : Rule) : Act Ω := fun w t => c t (observed Y t w)
def discounted (P : Act Ω → Measure Ω) (a f : Act Ω) :=
  ∫ w, (∫ t in Ici (0:ℝ), Real.exp (-t) * f w t) ∂P a
def util (P : Act Ω → Measure Ω) (θ : ℝ) (Y : Act Ω) (c : Rule) (a : Act Ω) :=
  discounted P a (fun w t => θ*wage Y c w t - cost (a w t))
def profit (P : Act Ω → Measure Ω) (Y : Act Ω) (c : Rule) (a : Act Ω) :=
  discounted P a (fun w t => a w t - wage Y c w t)
def legal (a : Act Ω) := ∀ w t, effort (a w t)
def nilAct : Act Ω := fun _ _ => 0
def nilRule : Rule := fun _ _ => 0

-- The sign arguments hold even for arbitrary distinct probability laws of
-- deviations. Hence no comparison silently replaces a deviator's measure.
theorem noGain (P : Act Ω → Measure Ω) (Y : Act Ω) (θ : ℝ)
    (a : Act Ω) (ha : legal a) :
    util P θ Y nilRule a ≤ util P θ Y nilRule nilAct ∧
    util P θ Y nilRule nilAct = 0 ∧ profit P Y nilRule nilAct = 0 := by
  have hu : util P θ Y nilRule nilAct = 0 := by
    simp [util,discounted,wage,nilRule,nilAct,cost]
  refine ⟨?_,hu,by simp [profit,discounted,wage,nilRule,nilAct]⟩
  rw [hu]
  apply integral_nonpos
  intro w
  apply integral_nonpos
  intro t
  apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
  rcases ha w t with h|h <;> simp [wage,cost,nilRule,h]

theorem profitCap (P : Act Ω → Measure Ω) (Y : Act Ω) (c : Rule) (a : Act Ω)
    (ha : legal a) (hc : ∀ t x, 0 ≤ c t x) : profit P Y c a ≤ 0 := by
  apply integral_nonpos
  intro w
  apply integral_nonpos
  intro t
  apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
  apply sub_nonpos.mpr
  exact le_trans (by rcases ha w t with h|h <;> linarith : a w t ≤ 0) (hc _ _)

-- frontierHJB exactly at critical, with linear utility and θg/θb = 2.
def H (x d c hb hg e : ℝ) :=
  (2*c-cost hg) + 2*(x-(c-cost hb)+e*(hg-hb)) + (1/2:ℝ)*d*e^2
def criticalChoice (x y : ℝ) : Prop :=
  ∃ d c hb hg e : ℝ, c ∈ Icc (0:ℝ) 1 ∧ enforces e hb ∧ enforces (2*e) hg ∧
    e ≤ 2*e ∧ y = H x d c hb hg e ∧
    ∀ c' b g e', c' ∈ Icc (0:ℝ) 1 → enforces e' b → effort g → H x d c' b g e' ≤ y

theorem zeroChosen (e a : ℝ) (he : 0 ≤ e) (ha : enforces e a) : a = 0 := by
  have hz := ha.2 0 (Or.inl rfl)
  rcases ha.1 with h|h
  · exact h
  · simp [score,h,cost] at hz
    linarith

theorem implementsZero (e : ℝ) (he : 0 ≤ e) : enforces e 0 := by
  refine ⟨Or.inl rfl,?_⟩
  rintro a (rfl|rfl) <;> simp [score,cost] <;> linarith

theorem noCriticalChoice (x y : ℝ) (hy : 2*x < y) : ¬ criticalChoice x y := by
  rintro ⟨d,c,b,g,e,hc,hb,hg,hord,hvalue,hmax⟩
  have he : 0 ≤ e := by linarith
  have hb0 := zeroChosen _ _ he hb
  have hg0 := zeroChosen _ _ (by linarith) hg
  have hh := hmax c 0 0 (2*e) hc (implementsZero _ (by linarith)) (Or.inl rfl)
  rw [hb0,hg0] at hvalue
  unfold H cost at hh hvalue
  linarith

-- geometry: strict concavity (frontierHJB meaning), endpoint values and critical.
theorem obstruction (U : ℝ → ℝ) (h0 : U 0 = 0) (h1 : U 1 = 2)
    (sc : ∀ a b t : ℝ, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → a ≠ b →
      t ∈ Ioo (0:ℝ) 1 → t*U a+(1-t)*U b < U (t*a+(1-t)*b))
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ¬ criticalChoice x (U x) := by
  have h := sc 1 0 x ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩ one_ne_zero hx
  rw [h1,h0] at h
  simp only [mul_one,mul_zero,add_zero] at h
  exact noCriticalChoice _ _ (by linarith)

#print axioms noGain
#print axioms profitCap
#print axioms obstruction
end Search510
end

noncomputable section
namespace Search510
open MeasureTheory Set
variable {Ω : Type} [MeasurableSpace Ω]

-- At the negative-effort parameter tuple already used by obstruction.
def theta (good : Bool) : ℝ := if good then 2 else 1
structure Column (Ω : Type) where
  c : Rule
  a : Bool → Act Ω
variable (P : Act Ω → Measure Ω) (Y : Act Ω)
def u0 (x : Column Ω) (i : Bool) := util P (theta i) Y x.c (x.a i)
def pi0 (x : Column Ω) (i : Bool) := profit P Y x.c (x.a i)
def responds (x : Column Ω) := (∀ t y, x.c t y ∈ Icc 0 1) ∧
  ∀ i, legal (x.a i) ∧ u0 P Y x i ∈ Icc 0 (theta i) ∧
    ∀ a, legal a → util P (theta i) Y x.c a ≤ u0 P Y x i
def screening (g b : Column Ω) :=
  responds P Y g ∧ responds P Y b ∧ 0 ≤ u0 P Y b false ∧ 0 ≤ u0 P Y g true ∧
  u0 P Y g false ≤ u0 P Y b false ∧ u0 P Y b true ≤ u0 P Y g true
def exclusion (g : Column Ω) :=
  responds P Y g ∧ u0 P Y g false ≤ 0 ∧ 0 ≤ u0 P Y g true
def menuProfit (g b : Column Ω) := (1/2:ℝ)*pi0 P Y g true + (1/2:ℝ)*pi0 P Y b false
def nilColumn : Column Ω := ⟨nilRule,fun _ => nilAct⟩

theorem nilResponse : responds P Y nilColumn := by
  refine ⟨fun _ _ => ⟨le_rfl,zero_le_one⟩,?_⟩
  intro i
  refine ⟨fun _ _ => Or.inl rfl,?_,fun a ha => (noGain P Y (theta i) a ha).1⟩
  have he : u0 P Y nilColumn i = 0 :=
    (noGain P Y (theta i) nilAct (fun _ _ => Or.inl rfl)).2.1
  rw [he]
  cases i <;> norm_num [theta]

theorem primitiveValues :
    IsGreatest {v | ∃ g b, screening P Y g b ∧ menuProfit P Y g b = v} (0:ℝ) ∧
    IsGreatest {v | ∃ g, exclusion P Y g ∧ pi0 P Y g true = v} (0:ℝ) := by
  have hn := nilResponse P Y
  have hu (i : Bool) : u0 P Y nilColumn i = 0 :=
    (noGain P Y (theta i) nilAct (fun _ _ => Or.inl rfl)).2.1
  have hp (i : Bool) : pi0 P Y nilColumn i = 0 :=
    (noGain P Y (theta i) nilAct (fun _ _ => Or.inl rfl)).2.2
  have bound (x : Column Ω) (h : responds P Y x) (i : Bool) : pi0 P Y x i ≤ 0 :=
    profitCap P Y x.c (x.a i) (h.2 i).1 (fun t y => (h.1 t y).1)
  constructor
  · refine ⟨⟨nilColumn,nilColumn,?_,?_⟩,?_⟩
    · simp [screening,hn,hu]
    · simp [menuProfit,hp]
    rintro _ ⟨g,b,h,rfl⟩
    unfold menuProfit
    linarith [bound g h.1 true,bound b h.2.1 false]
  refine ⟨⟨nilColumn,?_,hp true⟩,?_⟩
  · simp [exclusion,hn,hu]
  rintro _ ⟨g,h,rfl⟩
  exact bound g h.1 true

#print axioms nilResponse
#print axioms primitiveValues
end Search510
end


noncomputable section
namespace Search510.Menus
open MeasureTheory Set
-- Each element of A is an admissible (possibly deviating) effort process.
-- Each law depends upon that effort. The same column can be accepted
-- by either type under the same public wage rule.
variable {Ω A : Type} [MeasurableSpace Ω]
structure Market (Ω A : Type) [MeasurableSpace Ω] where
  θ : Bool → ℝ
  order : θ false < θ true
  p : Bool → ℝ
  R : ℝ
  r : ℝ
  discount : 0 < r
  P : A → Measure Ω
  drift : A → Ω → ℝ → ℝ
  effortCost : A → Ω → ℝ → ℝ
  u : ℝ → ℝ
structure Offer (Ω A : Type) where
  wage : Ω → ℝ → ℝ
  response : Bool → A
variable (m : Market Ω A)
def flow (b : Offer Ω A) (i : Bool) (a : A) (w : Ω) (s : ℝ) :=
  m.r * Real.exp (-m.r*s) * (m.θ i*m.u (b.wage w s)-m.effortCost a w s)
def discountedFlow (b : Offer Ω A) (i : Bool) (a : A) (w : Ω) :=
  ∫ s in Ici (0:ℝ), flow m b i a w s
def payoff (b : Offer Ω A) (i : Bool) (a : A) :=
  ∫ w, discountedFlow m b i a w ∂m.P a
def utility (b : Offer Ω A) (i : Bool) := payoff m b i (b.response i)
def margin (b : Offer Ω A) (i : Bool) :=
  ∫ w, (∫ s in Ici (0:ℝ), m.r*Real.exp (-m.r*s) *
    (m.drift (b.response i) w s - b.wage w s)) ∂m.P (b.response i)
def credible (b : Offer Ω A) :=
  (∀ w s, 0 ≤ m.u (b.wage w s)) ∧
  ∀ i a, (∀ w, IntegrableOn (flow m b i a w) (Ici 0)) ∧
    Integrable (discountedFlow m b i a) (m.P a) ∧ payoff m b i a ≤ utility m b i

theorem preference (b : Offer Ω A) (hb : credible m b) :
    utility m b false ≤ utility m b true := by
  let a := b.response false
  apply le_trans _ (hb.2 true a).2.2
  apply integral_mono (hb.2 false a).2.1 (hb.2 true a).2.1
  intro w
  apply integral_mono ((hb.2 false a).1 w) ((hb.2 true a).1 w)
  intro s
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_le_mul_of_nonneg_right m.order.le (hb.1 w s)) _)
    (mul_nonneg m.discount.le (Real.exp_pos _).le)

def direct (g b : Offer Ω A) :=
  m.R ≤ utility m b false ∧
  (∀ a, payoff m g false a ≤ utility m b false) ∧
  (∀ a, payoff m b true a ≤ utility m g true)
def screenSet (g b : Offer Ω A) :=
  m.R ≤ utility m b false ∧ m.R ≤ utility m g true ∧
  utility m g false ≤ utility m b false ∧ utility m b true ≤ utility m g true
def excludeSet (g : Offer Ω A) :=
  utility m g false ≤ m.R ∧ m.R ≤ utility m g true
theorem trueReports (g b : Offer Ω A) (hg : credible m g) (hb : credible m b) :
    direct m g b ↔ screenSet m g b := by
  constructor
  · rintro ⟨hr,h1,h2⟩
    have hy : utility m b true ≤ utility m g true := h2 _
    exact ⟨hr,(hr.trans (preference m b hb)).trans hy,h1 _,hy⟩
  rintro ⟨hr,_,h1,h2⟩
  exact ⟨hr,fun a => (hg.2 false a).2.2.trans h1,fun a => (hb.2 true a).2.2.trans h2⟩
theorem oneOffer (g : Offer Ω A) (hg : credible m g) :
    ((∀ a, payoff m g false a ≤ m.R) ∧ m.R ≤ utility m g true) ↔ excludeSet m g := by
  constructor
  · exact fun h => ⟨h.1 _,h.2⟩
  exact fun h => ⟨fun a => (hg.2 false a).2.2.trans h.1,h.2⟩

-- Q comprises the public-history restrictions common to the two formulations.
-- The graph keeps both regimes and every attainable expected margin, including
-- weight zero on either type. No attainment of the supremum is assumed.
def graph (Q : Set (Offer Ω A)) (structured screen : Bool) :=
  {v : ℝ | ∃ g ∈ Q, credible m g ∧
    if screen then ∃ b ∈ Q, credible m b ∧
      (if structured then screenSet m g b else direct m g b) ∧
      v = m.p true * margin m g true + m.p false * margin m b false
    else (if structured then excludeSet m g else
      ((∀ a, payoff m g false a ≤ m.R) ∧ m.R ≤ utility m g true)) ∧ v = margin m g true}
theorem bothMarkets (Q : Set (Offer Ω A)) (screen : Bool) :
    graph m Q false screen = graph m Q true screen := by
  ext v
  simp only [graph,Set.mem_setOf_eq,Bool.false_eq_true,if_false,if_true]
  apply exists_congr
  intro g
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hg
  cases screen
  · simp only [Bool.false_eq_true,if_false,oneOffer m g hg]
  simp only [if_true]
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hb
  rw [trueReports m g b hg hb]
#print axioms preference
#print axioms trueReports
#print axioms oneOffer
#print axioms bothMarkets
end Search510.Menus
end


noncomputable section
namespace Search510.Negative
open Search510 MeasureTheory Set
-- Same legal parameters as before except R=1. P is the effort-dependent
-- law of output. Nothing requires the distributions of two acts to coincide.
variable {Ω : Type} [MeasurableSpace Ω]
variable (P : Act Ω → Measure Ω) (Y : Act Ω)
def present (f : Act Ω) (w : Ω) :=
  ∫ t in Ici (0:ℝ), Real.exp (-t) * f w t
def finite (a f : Act Ω) :=
  (∀ w, IntegrableOn (fun t => Real.exp (-t)*f w t) (Ici (0:ℝ))) ∧
    Integrable (present f) (P a)
theorem scaleUpper (a f g : Act Ω) (r : ℝ) (hf : finite P a f) (hg : finite P a g)
    (h : ∀ w t, f w t ≤ r*g w t) : discounted P a f ≤ r*discounted P a g := by
  change (∫ w, present f w ∂P a) ≤ r * ∫ w, present g w ∂P a
  rw [← integral_mul_left]
  apply integral_mono hf.2 (hg.2.const_mul r)
  intro w
  change present f w ≤ r * present g w
  unfold present
  rw [← integral_mul_left]
  apply integral_mono (hf.1 w) ((hg.1 w).const_mul r)
  intro t
  dsimp
  rw [mul_left_comm r]
  exact mul_le_mul_of_nonneg_left (h w t) (Real.exp_pos _).le

theorem unitPV : (∫ t in Ici (0:ℝ), Real.exp (-t)) = 1 := by
  rw [integral_Ici_eq_integral_Ioi,integral_exp_neg_Ioi_zero]
theorem finiteConstant (a : Act Ω) (hp : IsProbabilityMeasure (P a)) (c : ℝ) :
    finite P a (fun _ _ => c) := by
  letI := hp
  have hm : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Ici (0:ℝ)) := by
    by_contra hn
    have h := integral_undef hn
    rw [unitPV] at h
    norm_num at h
  exact ⟨fun _ => hm.integrable.mul_const c, integrable_const _⟩
theorem constantPV (a : Act Ω) (hp : IsProbabilityMeasure (P a)) (c : ℝ) :
    discounted P a (fun _ _ => c) = c := by
  letI := hp
  simp [discounted,integral_mul_right,unitPV]

def agentCash (c : Rule) (a : Act Ω) (i : Bool) : Act Ω :=
  fun w t => theta i * wage Y c w t - cost (a w t)
def firmCash (c : Rule) (a : Act Ω) : Act Ω :=
  fun w t => a w t - wage Y c w t
-- Only the bounded real payoffs of the two proposed responses need be
-- integrated in the upper bound. The deviation test still covers all acts.
def goodColumn (x : Column Ω) :=
  responds P Y x ∧ ∀ i, finite P (x.a i) (firmCash Y x.c (x.a i)) ∧
    ∀ j, finite P (x.a i) (agentCash Y x.c (x.a i) j)
theorem unitCap (x : Column Ω) (hx : goodColumn P Y x) (i : Bool) :
    u0 P Y x i ≤ -theta i * pi0 P Y x i := by
  apply scaleUpper P _ _ _ _ ((hx.2 i).2 i) (hx.2 i).1
  intro w t
  have ha : x.a i w t ≤ 0 := by
    rcases (hx.1.2 i).1 w t with h|h <;> linarith
  unfold agentCash firmCash cost
  have ht : 0 ≤ theta i := by cases i <;> norm_num [theta]
  linarith [mul_nonneg ht (neg_nonneg.mpr ha)]

-- Good type can follow the bad type's actual optimal act in the very same
-- column. Bad type's effort costs are nonnegative, so the factor is two.
theorem doubleRent (x : Column Ω) (hx : goodColumn P Y x) :
    2 * u0 P Y x false ≤ u0 P Y x true := by
  have hn := scaleUpper P (x.a false) (agentCash Y x.c (x.a false) false)
      (agentCash Y x.c (x.a false) true) (1/2) ((hx.2 false).2 false) ((hx.2 false).2 true)
  have ht : ∀ w t, agentCash Y x.c (x.a false) false w t ≤
      1/2 * agentCash Y x.c (x.a false) true w t := by
    intro w t
    have ha : x.a false w t ≤ 0 := by
      rcases (hx.1.2 false).1 w t with h|h <;> linarith
    norm_num [agentCash,theta,cost]
    linarith
  have hb : u0 P Y x false ≤ 1/2 * util P (theta true) Y x.c (x.a false) := hn ht
  linarith [(hx.1.2 true).2.2 (x.a false) (hx.1.2 false).1]

def permitted (g b : Column Ω) :=
  goodColumn P Y g ∧ goodColumn P Y b ∧ 1 ≤ u0 P Y b false ∧
    u0 P Y g false ≤ u0 P Y b false ∧ u0 P Y b true ≤ u0 P Y g true
def alone (g : Column Ω) :=
  goodColumn P Y g ∧ u0 P Y g false ≤ 1 ∧ 1 ≤ u0 P Y g true
theorem screenCeiling (g b : Column Ω) (h : permitted P Y g b) :
    menuProfit P Y g b ≤ -1 := by
  obtain ⟨hg,hb,hr,_,ht⟩ := h
  have hz := unitCap P Y b hb false
  have hy := unitCap P Y g hg true
  norm_num [theta] at hz hy
  unfold menuProfit
  linarith [doubleRent P Y b hb]
theorem singleCeiling (g : Column Ω) (h : alone P Y g) :
    pi0 P Y g true ≤ -(1/2) := by
  have ht := unitCap P Y g h.1 true
  norm_num [theta] at ht
  linarith [h.2.2]

def pension (c : ℝ) : Column Ω := ⟨fun _ _ => c,fun _ => nilAct⟩
theorem pensionU (hp : IsProbabilityMeasure (P nilAct)) (c : ℝ) (i : Bool) :
    u0 P Y (pension c) i = theta i * c := by
  simp only [u0,pension,util,wage,nilAct,cost,neg_zero,sub_zero]
  exact constantPV P nilAct hp _
theorem pensionPi (hp : IsProbabilityMeasure (P nilAct)) (c : ℝ) (i : Bool) :
    pi0 P Y (pension c) i = -c := by
  simp only [pi0,pension,profit,wage,nilAct,zero_sub]
  exact constantPV P nilAct hp _

-- Pointwise nonpositive drift and nonnegative cost: deviations can change
-- P but cannot improve a constant salary. Bounds also hold for the broad
-- domain of all legal measurable acts.
theorem pensionOk (hp : ∀ a, IsProbabilityMeasure (P a)) (c : ℝ) (hc : c ∈ Icc 0 1) :
    goodColumn P Y (pension c) := by
  constructor
  · refine ⟨fun _ _ => hc,?_⟩
    intro i
    have hi : 0 ≤ theta i := by cases i <;> norm_num [theta]
    have h0 := mul_nonneg hi hc.1
    rw [pensionU P Y (hp _) c i]
    refine ⟨fun _ _ => Or.inl rfl,⟨h0,by simpa using mul_le_mul_of_nonneg_left hc.2 hi⟩,?_⟩
    intro a ha
    letI := hp a
    let f := agentCash Y (pension (Ω:=Ω) c).c a i
    have hb (w : Ω) : present f w ≤ theta i*c := by
      by_cases hint : IntegrableOn (fun t => Real.exp (-t)*f w t) (Ici (0:ℝ))
      · have hx : present f w ≤ ∫ t in Ici (0:ℝ), Real.exp (-t) * (theta i*c) := by
          apply integral_mono hint ((finiteConstant P a (hp a) (theta i*c)).1 w)
          intro t
          dsimp
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have he : a w t ≤ 0 := by rcases ha w t with h|h <;> linarith
          simp only [f,agentCash,pension,wage,cost]
          linarith
        rwa [integral_mul_right,unitPV,one_mul] at hx
      · unfold present
        rw [integral_undef hint]
        exact h0
    change (∫ w, present f w ∂P a) ≤ theta i*c
    by_cases hi' : Integrable (present f) (P a)
    · simpa using (integral_mono hi' (integrable_const (theta i*c)) hb)
    rw [integral_undef hi']
    exact h0
  intro i
  exact ⟨finiteConstant P nilAct (hp _) (0-c),
    fun j => finiteConstant P nilAct (hp _) (theta j*c-(-0))⟩

def screeningIncome := {v | ∃ g b, permitted P Y g b ∧ menuProfit P Y g b = v}
def singleIncome := {v | ∃ g, alone P Y g ∧ pi0 P Y g true = v}
theorem exactRegimes (hp : ∀ a, IsProbabilityMeasure (P a)) :
    IsGreatest (screeningIncome P Y) (-1) ∧
    IsGreatest (singleIncome P Y) (-(1/2)) := by
  constructor
  · refine ⟨⟨pension 1,pension 1,?_,?_⟩,?_⟩
    · have he := pensionOk P Y hp 1 ⟨zero_le_one,le_rfl⟩
      exact ⟨he,he,by rw [pensionU P Y (hp _)]; norm_num [theta],le_rfl,le_rfl⟩
    · unfold menuProfit
      rw [pensionPi P Y (hp _),pensionPi P Y (hp _)]
      norm_num
    rintro _ ⟨g,b,h,rfl⟩
    exact screenCeiling P Y g b h
  refine ⟨⟨pension (1/2),?_,pensionPi P Y (hp _) _ _⟩,?_⟩
  · refine ⟨pensionOk P Y hp _ (by constructor <;> norm_num),?_,?_⟩ <;>
      rw [pensionU P Y (hp _)] <;> norm_num [theta]
  rintro _ ⟨g,h,rfl⟩
  exact singleCeiling P Y g h
#print axioms scaleUpper
#print axioms unitPV
#print axioms finiteConstant
#print axioms constantPV
#print axioms unitCap
#print axioms doubleRent
#print axioms screenCeiling
#print axioms singleCeiling
#print axioms pensionU
#print axioms pensionPi
#print axioms pensionOk
#print axioms exactRegimes
end Search510.Negative
end


noncomputable section
namespace Search510.Negative
open Search510 MeasureTheory Set
variable {Ω : Type} [MeasurableSpace Ω]
variable (P : Act Ω → Measure Ω) (Y : Act Ω)
def concaveFront (U : ℝ → ℝ) :=
  U 0 = 0 ∧ U 1 = 2 ∧
  ∀ a b t : ℝ, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → a ≠ b →
    t ∈ Ioo (0:ℝ) 1 → t*U a+(1-t)*U b < U (t*a+(1-t)*b)
-- Projection of the global feedback rows onto the one critical point.
-- If the ordering is imposed, even this projection must be feasible.
def orderedCertificate :=
  ∃ U, concaveFront U ∧ ∃ x ∈ Ioo (0:ℝ) 1, criticalChoice x (U x)
theorem impossibleCertificate : ¬ orderedCertificate := by
  rintro ⟨U,⟨h0,h1,hc⟩,x,hx,hsel⟩
  exact obstruction U h0 h1 hc x hx hsel

-- The primitive optimum is on the lower face. In its interior the upper
-- feedback is never queried. At a common endpoint its prescribed values
-- coincide with the constant retirement rule. Both sensitivities vanish.
def retirementPath (c : ℝ) :=
  c ∈ Icc (0:ℝ) 1 ∧ ∀ i : Bool, ∀ t : ℝ, 0 ≤ t →
    (theta i * c) ∈ Icc 0 (theta i) ∧ enforces 0 0 ∧
    theta i*c - (theta i*c - cost 0) + 0*(0-0) = 0 ∧
    (theta i*c)/theta i = c
theorem retirementOk (c : ℝ) (hc : c ∈ Icc 0 1) : retirementPath c := by
  refine ⟨hc,?_⟩
  intro i t ht
  have h : 0 < theta i := by cases i <;> norm_num [theta]
  exact ⟨⟨mul_nonneg h.le hc.1,by simpa using mul_le_mul_of_nonneg_left hc.2 h.le⟩,
    implementsZero _ le_rfl,by simp [cost],by cases i <;> norm_num [theta] <;> ring⟩

theorem offUpper (U : ℝ → ℝ) (hU : concaveFront U) :
    (1:ℝ) < U (1/2) ∧ U 1 = 2 := by
  have h := hU.2.2 1 0 (1/2) ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩
    one_ne_zero (by constructor <;> norm_num)
  rw [hU.1,hU.2.1] at h
  norm_num at h
  exact ⟨h,hU.2.1⟩

def primitiveIncomes := screeningIncome P Y ∪ singleIncome P Y
def withOrdering := {v | v ∈ primitiveIncomes P Y ∧ orderedCertificate}
theorem separationIfMandatory (hp : ∀ a, IsProbabilityMeasure (P a)) :
    IsGreatest (primitiveIncomes P Y) (-(1/2)) ∧
    withOrdering P Y = ∅ := by
  obtain ⟨hS,hD⟩ := exactRegimes P Y hp
  constructor
  · refine ⟨Or.inr hD.1,?_⟩
    rintro v (hs|hd)
    · exact (hS.2 hs).trans (by norm_num)
    · exact hD.2 hd
  ext v
  simp [withOrdering,impossibleCertificate]

-- For any policy test that allows the constant retirement contracts, both
-- regime values are unchanged. This includes every pathwise upper-boundary
-- test that only acts upon reaching that boundary and respects the endpoints.
theorem unchangedIfRetirementsRemain (hp : ∀ a, IsProbabilityMeasure (P a))
    (Q : Set (Column Ω)) (hQ : ∀ c, retirementPath c → pension c ∈ Q) :
    IsGreatest {v | ∃ g ∈ Q, ∃ b ∈ Q, permitted P Y g b ∧ menuProfit P Y g b = v} (-1) ∧
    IsGreatest {v | ∃ g ∈ Q, alone P Y g ∧ pi0 P Y g true = v} (-(1/2)) := by
  have h1 := hQ 1 (retirementOk 1 ⟨zero_le_one,le_rfl⟩)
  have h2 := hQ (1/2) (retirementOk _ (by constructor <;> norm_num))
  constructor
  · refine ⟨⟨pension 1,h1,pension 1,h1,?_,?_⟩,?_⟩
    · have he := pensionOk P Y hp 1 ⟨zero_le_one,le_rfl⟩
      exact ⟨he,he,by rw [pensionU P Y (hp _)]; norm_num [theta],le_rfl,le_rfl⟩
    · unfold menuProfit
      rw [pensionPi P Y (hp _),pensionPi P Y (hp _)]
      norm_num
    rintro _ ⟨g,_,b,_,h,rfl⟩
    exact screenCeiling P Y g b h
  refine ⟨⟨pension (1/2),h2,?_,pensionPi P Y (hp _) _ _⟩,?_⟩
  · refine ⟨pensionOk P Y hp _ (by constructor <;> norm_num),?_,?_⟩ <;>
      rw [pensionU P Y (hp _)] <;> norm_num [theta]
  rintro _ ⟨g,_,h,rfl⟩
  exact singleCeiling P Y g h
#print axioms impossibleCertificate
#print axioms retirementOk
#print axioms offUpper
#print axioms separationIfMandatory
#print axioms unchangedIfRetirementsRemain
end Search510.Negative
end


noncomputable section
namespace Search510.Negative
open Search510 MeasureTheory Set
variable {Ω : Type} [MeasurableSpace Ω]
variable (P : Act Ω → Measure Ω) (Y : Act Ω)
-- Coordinates: wage, bad effort, good effort, bad sensitivity, good sensitivity.
abbrev Feedback := ℝ → ℝ × ℝ × ℝ × ℝ × ℝ
def endpoints (F : Feedback) := F 0 = (0,0,0,0,0) ∧ F 2 = (1,0,0,0,0)
def hitRule (U : ℝ → ℝ) (F : Feedback) (c : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → 2*c = U c → F (2*c) = (c,0,0,0,0)

theorem actualHits (U : ℝ → ℝ) (F : Feedback) (hu : concaveFront U)
    (hf : endpoints F) (c : ℝ) (hc : retirementPath c) : hitRule U F c := by
  intro t _ h
  rcases hc.1.1.eq_or_lt with h0|h0
  · rw [← h0,mul_zero]
    exact hf.1
  rcases hc.1.2.eq_or_lt with h1|h1
  · rw [h1,mul_one]
    exact hf.2
  have hs := hu.2.2 1 0 c ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩
    one_ne_zero ⟨h0,h1⟩
  rw [hu.1,hu.2.1] at hs
  simp only [mul_one,mul_zero,add_zero] at hs
  exfalso
  linarith

-- A subset of admissible columns suffices for both lower bounds.
def pathRetirements (U : ℝ → ℝ) (F : Feedback) : Set (Column Ω) :=
  {x | ∃ c, retirementPath c ∧ hitRule U F c ∧ x = pension c}
theorem actualHitOptima (hp : ∀ a, IsProbabilityMeasure (P a))
    (U : ℝ → ℝ) (F : Feedback) (hu : concaveFront U) (hf : endpoints F) :
    IsGreatest {v | ∃ g ∈ pathRetirements U F, ∃ b ∈ pathRetirements U F,
      permitted P Y g b ∧ menuProfit P Y g b = v} (-1) ∧
    IsGreatest {v | ∃ g ∈ pathRetirements U F, alone P Y g ∧ pi0 P Y g true = v} (-(1/2)) :=
  unchangedIfRetirementsRemain P Y hp _ fun c hc => ⟨c,hc,actualHits U F hu hf c hc,rfl⟩

-- A pointwise critical HJB maximizer without the reported ordering.
-- The numerical jet is U(1/2)=6/5, U'=2, U''=-8/5. This is a local
-- consistency check, not an assertion that the entire frontier exists.
theorem unorderedAtCritical :
    enforces (-1) (-1) ∧ enforces (2*(-1)) (-1) ∧
    H (1/2) (-(8/5)) 1 (-1) (-1) (-1) = 6/5 ∧
    (∀ c b g e, c ∈ Icc (0:ℝ) 1 → enforces e b → effort g →
      H (1/2) (-(8/5)) c b g e ≤ 6/5) ∧ ¬criticalChoice (1/2) (6/5) := by
  refine ⟨⟨Or.inr rfl,?_⟩,⟨Or.inr rfl,?_⟩,by norm_num [H,cost],?_,
    noCriticalChoice _ _ (by norm_num)⟩
  · rintro a (rfl|rfl) <;> norm_num [score,cost]
  · rintro a (rfl|rfl) <;> norm_num [score,cost]
  intro c b g e _ hb hg
  rcases hb.1 with h|h
  · have he := hb.2 (-1) (Or.inr rfl)
    simp [h,score,cost] at he
    rcases hg with rfl|rfl
    · unfold H cost
      rw [h]
      linarith [sq_nonneg e]
    · have ha : 0 ≤ (e+1)*(4*e+6) := mul_nonneg (by linarith) (by linarith)
      unfold H cost
      rw [h]
      linarith
  have he := hb.2 0 (Or.inl rfl)
  simp [h,score,cost] at he
  have ha : 0 ≤ (e+1)*(e-1) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  rcases hg with rfl|rfl <;> unfold H cost <;> rw [h] <;> linarith
#print axioms actualHits
#print axioms actualHitOptima
#print axioms unorderedAtCritical
end Search510.Negative
end


noncomputable section
namespace Search510.Negative
open Search510 MeasureTheory Set
open scoped BigOperators
-- Test whether one global function satisfying the HJB maximum, tangency,
-- implementation and salary switch can ALSO satisfy the ordering statement.
def hamiltonian (x s d c hb hg e : ℝ) :=
  2*c-cost hg + s*(x-(c-cost hb)+e*(hg-hb))+(1/2:ℝ)*d*e^2
def frontierSelection (U slope curve : ℝ → ℝ) (xstar : ℝ) (F : Feedback) :=
  endpoints F ∧ xstar ∈ Ioo (0:ℝ) 1 ∧ slope xstar = 2 ∧
  ∀ x ∈ Ioo (0:ℝ) 1, ∃ c b g e f : ℝ, F (U x) = (c,b,g,e,f) ∧
    c = (if x < xstar then 0 else 1) ∧ f = slope x*e ∧ enforces e b ∧ enforces f g ∧
    U x = hamiltonian x (slope x) (curve x) c b g e ∧
    ∀ c' b' g' e', c' ∈ Icc (0:ℝ) 1 → enforces e' b' → effort g' →
      hamiltonian x (slope x) (curve x) c' b' g' e' ≤ U x
def sortedRows (U slope : ℝ → ℝ) (F : Feedback) :=
  ∀ x ∈ Ioo (0:ℝ) 1, ∀ c b g e f, F (U x) = (c,b,g,e,f) →
    1 < slope x ∧ b ≤ g ∧ e ≤ f

theorem globalConflict (U slope curve : ℝ → ℝ) (xstar : ℝ) (F : Feedback)
    (hu : concaveFront U) (hs : frontierSelection U slope curve xstar F) :
    ¬ sortedRows U slope F := by
  intro ho
  obtain ⟨_,hx,hder,hsel⟩ := hs
  obtain ⟨c,b,g,e,f,heq,hc,hf,hb,hg,hv,hm⟩ := hsel xstar hx
  have hord := (ho xstar hx c b g e f heq).2.2
  rw [hder] at hf hv hm
  rw [hf] at hg hord
  have hcc : c ∈ Icc (0:ℝ) 1 := by
    rw [hc,if_neg (lt_irrefl _)]
    exact ⟨zero_le_one,le_rfl⟩
  exact impossibleCertificate ⟨U,hu,xstar,hx,curve xstar,c,b,g,e,hcc,hb,hg,hord,hv,hm⟩

variable {Ω : Type} [instW : MeasurableSpace Ω]
structure History (Ω : Type) where
  atTime : ℝ → MeasurableSpace Ω
-- On the two retirement witnesses the public controls are deterministic.
-- Every finite stochastic sum is zero since the sensitivities vanish.
def publicPension (G : History Ω) (c : ℝ) :=
  ∀ t : ℝ, 0 ≤ t →
    Measurable[(inferInstance : MeasurableSpace (Icc (0:ℝ) t)).prod (G.atTime t)]
      (fun _ : Icc (0:ℝ) t × Ω => (c,(0:ℝ),(0:ℝ),(0:ℝ),(0:ℝ))) ∧
    (∫ _s in Icc (0:ℝ) t, ((0:ℝ)^2)) < 1
theorem publicRule (G : History Ω) (c : ℝ) : publicPension G c := by
  intro t _
  exact ⟨measurable_const,by simp⟩

def responseAtDates (P : Act Ω → Measure Ω) (Y : Act Ω)
    (G : History Ω) (c : ℝ) :=
  @responds Ω instW P Y (pension c) ∧ ∀ (i : Bool) (t : ℝ), 0 ≤ t →
    Measurable[G.atTime t] (fun _ : Ω => theta i*c) ∧
    ∀ A : Set Ω, MeasurableSet[G.atTime t] A →
      (∫ _w in A, (∫ s in Ici (0:ℝ), Real.exp (-s) *
         (theta i * wage Y (pension (Ω:=Ω) c).c _w (t+s) -
          cost ((pension c).a i _w (t+s)))) ∂P ((pension c).a i)) =
      ∫ _w in A, theta i*c ∂P ((pension c).a i)
theorem allDates (P : Act Ω → Measure Ω) (Y : Act Ω) (G : History Ω)
    (hp : ∀ a, IsProbabilityMeasure (P a)) (c : ℝ) (hc : c ∈ Icc 0 1) :
    responseAtDates (instW:=instW) P Y G c := by
  refine ⟨(pensionOk P Y hp c hc).1,?_⟩
  intro i t _
  refine ⟨measurable_const,?_⟩
  intro A _
  simp [pension,wage,nilAct,cost,integral_mul_right,unitPV]

def pensionDynamics (c : ℝ) :=
  ∀ i : Bool, enforces 0 0 ∧ theta i*c ∈ Icc 0 (theta i) ∧
   (∀ (t : ℝ) (n : ℕ) (innovation : ℕ → ℝ),
    theta i*c = theta i*c +
       (∫ _s in Icc 0 t, theta i*c - (theta i*c-cost 0)) +
       ∑ k in Finset.range n, (0:ℝ) * innovation k) ∧
   Filter.Tendsto (fun t : ℝ => Real.exp (-t)*(theta i*c)) Filter.atTop (nhds 0)
theorem stationaryDynamics (c : ℝ) (hc : retirementPath c) : pensionDynamics c := by
  intro i
  refine ⟨implementsZero _ le_rfl,(hc.2 i 0 le_rfl).1,?_,?_⟩
  · intro t n x
    simp [cost]
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (theta i*c)

theorem perpetualCredibility (P : Act Ω → Measure Ω) (Y : Act Ω)
    (G : History Ω) (hp : ∀ a, IsProbabilityMeasure (P a))
    (c : ℝ) (hc : c ∈ Icc 0 1) :
    ∀ t : ℝ, 0 ≤ t → ∃ v ∈ Icc (0:ℝ) 1,
      publicPension G v ∧ responseAtDates (instW:=instW) P Y G v ∧ pensionDynamics v ∧
      (∀ i, theta i*c = @u0 Ω instW P Y (pension v) i) := by
  intro t _
  exact ⟨c,hc,publicRule G c,allDates (instW:=instW) P Y G hp c hc,stationaryDynamics c
    (retirementOk c hc),fun i => (pensionU P Y (hp _) c i).symm⟩
#print axioms globalConflict
#print axioms publicRule
#print axioms allDates
#print axioms stationaryDynamics
#print axioms perpetualCredibility
end Search510.Negative
end


noncomputable section
namespace Search510.SquareRoot
open Search510 MeasureTheory Set
-- r = σ = aM = cM = G(1) = 1, R = 1/2, θb = 1, θg = 2, pb = pg = 1/2.
-- Both reports receive the same deterministic schedule. Effort is 0 or 1.
-- The formulas below refer to the primitive screening problem (2.1)--(2.4).
def cut : ℝ := Real.log 2
def salary (t : ℝ) : ℝ := if cut ≤ t then 1 else 0
theorem cut_pos : 0 < cut := Real.log_pos (by norm_num)
theorem cashRange (t : ℝ) : salary t ∈ Icc (0:ℝ) 1 ∧ Real.sqrt (salary t) = salary t := by
  unfold salary
  split <;> norm_num
theorem cashMeasurable : Measurable salary := by
  exact Measurable.ite (p := fun t : ℝ => cut ≤ t) (measurableSet_Ici : MeasurableSet (Ici cut))
    measurable_const measurable_const

variable {Ω : Type} [instΩ : MeasurableSpace Ω]
-- On every public filtration, the payment and effort recommendation are progressive.
def publicSchedule (c : ℝ → ℝ) (G : ℝ → MeasurableSpace Ω) : Prop :=
  ∀ u : ℝ, 0 ≤ u →
    Measurable[(inferInstance : MeasurableSpace (Icc (0:ℝ) u)).prod (G u)]
      (fun p : Icc (0:ℝ) u × Ω => (c p.1, (0:ℝ)))
theorem publicBoth (G : ℝ → MeasurableSpace Ω) : publicSchedule salary G := by
  intro u _
  letI : MeasurableSpace Ω := G u
  exact (cashMeasurable.comp (measurable_subtype_coe.comp measurable_fst)).prod_mk
    measurable_const

-- Each half carries discounted mass 1/2. The second part is a closed ray.
theorem halfPV :
    IntegrableOn (fun t => Real.exp (-t) * salary t) (Ici (0:ℝ)) ∧
    (∫ t in Ici (0:ℝ), Real.exp (-t) * salary t) = 1/2 := by
  have he : (fun t => Real.exp (-t) * salary t) =
      (Ici cut).indicator (fun t : ℝ => Real.exp (-t)) := by
    funext t
    by_cases ht : cut ≤ t <;> simp [salary,Set.indicator,ht]
  have hi : Ici (0:ℝ) ∩ Ici cut = Ici cut := by
    ext t
    exact ⟨fun h => h.2,fun h => ⟨le_trans cut_pos.le h,h⟩⟩
  have hv : (∫ t in Ici (0:ℝ), Real.exp (-t) * salary t) = 1/2 := by
    rw [he,setIntegral_indicator measurableSet_Ici,hi,integral_Ici_eq_integral_Ioi,
      integral_exp_neg_Ioi,Real.exp_neg,cut,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  refine ⟨?_,hv⟩
  by_contra hn
  have h := integral_undef hn
  rw [hv] at h
  norm_num at h

-- Actual cash under an arbitrary effort law. Finite discounted flows are
-- required explicitly for the comparison, including all bounded admissible efforts.
variable (P : Act Ω → Measure Ω)
def manager (c : ℝ → ℝ) (i : Bool) (a : Act Ω) : Act Ω :=
  fun w t => theta i * Real.sqrt (c t) - a w t
def U (c : ℝ → ℝ) (i : Bool) (a : Act Ω) : ℝ :=
  discounted P a (manager c i a)
def J (c : ℝ → ℝ) (a : Act Ω) : ℝ :=
  discounted P a (fun w t => a w t - c t)
def allowed (c : ℝ → ℝ) (i : Bool) (a : Act Ω) : Prop :=
  (∀ w t, a w t = 0 ∨ a w t = 1) ∧ Negative.finite P a (manager c i a)

theorem deterministic (hp : ∀ a, IsProbabilityMeasure (P a)) (a : Act Ω) (i : Bool) :
    Negative.finite P a (manager salary i nilAct) ∧
    discounted P a (manager salary i nilAct) = theta i * (1/2) := by
  letI := hp a
  have he : manager (Ω:=Ω) salary i nilAct = fun _ t => theta i * salary t := by
    funext w t
    simp only [manager,nilAct,(cashRange t).2,sub_zero]
  rw [he]
  have hfn : (fun t : ℝ => Real.exp (-t) * (theta i * salary t)) =
      fun t => theta i * (Real.exp (-t) * salary t) := by
    funext t
    ring
  constructor
  · constructor
    · intro w
      rw [hfn]
      exact halfPV.1.integrable.const_mul _
    · exact integrable_const _
  · unfold discounted
    simp only [hfn,integral_mul_left,halfPV.2]
    simp

theorem best (hp : ∀ a, IsProbabilityMeasure (P a)) (i : Bool) :
    allowed P salary i nilAct ∧ U P salary i nilAct = theta i * (1/2) ∧
    ∀ a, allowed P salary i a → U P salary i a ≤ U P salary i nilAct := by
  obtain ⟨hf,hu⟩ := deterministic P hp nilAct i
  refine ⟨⟨fun _ _ => Or.inl rfl,hf⟩,hu,?_⟩
  intro a ha
  obtain ⟨hf',hu'⟩ := deterministic P hp a i
  have h := Negative.scaleUpper P a (manager salary i a) (manager salary i nilAct) 1
    ha.2 hf' (by
      intro w t
      simp only [manager,nilAct,sub_zero,one_mul]
      rcases ha.1 w t with he|he <;> rw [he] <;> linarith)
  unfold U
  rw [hu',one_mul] at h
  rw [hu]
  exact h

-- A menu with identical reports and recommendation 0. Quantifying over j
-- below includes both truthful acceptance and the other report.
def primitive (c : ℝ → ℝ) (G : Negative.History Ω) : Prop :=
  publicSchedule c G.atTime ∧ (∀ t, c t ∈ Icc (0:ℝ) 1) ∧
  ∀ i : Bool, @allowed Ω instΩ P c i nilAct ∧ (1/2:ℝ) ≤ @U Ω instΩ P c i nilAct ∧
    ∀ (_j : Bool) (a : Act Ω), @allowed Ω instΩ P c i a →
      @U Ω instΩ P c i a ≤ @U Ω instΩ P c i nilAct

theorem bothReports (hp : ∀ a, IsProbabilityMeasure (P a)) (G : Negative.History Ω) :
    @primitive Ω instΩ P salary G := by
  refine ⟨publicBoth G.atTime,fun t => (cashRange t).1,?_⟩
  intro i
  obtain ⟨ha,hu,hb⟩ := @best Ω instΩ P hp i
  exact ⟨ha,by rw [hu]; cases i <;> norm_num [theta],fun _ => hb⟩

theorem promisedPair (hp : ∀ a, IsProbabilityMeasure (P a)) :
    U P salary false nilAct = 1/2 ∧ U P salary true nilAct = 1 := by
  constructor
  · rw [(best P hp false).2.1]
    norm_num [theta]
  · rw [(best P hp true).2.1]
    norm_num [theta]

theorem actualMargin (hp : ∀ a, IsProbabilityMeasure (P a)) :
    J P salary nilAct = -(1/2) := by
  letI := hp nilAct
  simp [J,discounted,nilAct,mul_neg,integral_neg,halfPV.2]

-- Necessary consequence of original.json retirement at the hitting time 0.
-- This only uses the cash row, so no choice of later controls can repair it.
def cashAtLower (c : ℝ → ℝ) (x y : ℝ) : Prop :=
  y = 2*x → ∀ t, 0 ≤ t → c t = x^2

theorem noRetirement (hp : ∀ a, IsProbabilityMeasure (P a)) :
    ¬ cashAtLower salary (U P salary false nilAct) (U P salary true nilAct) := by
  rw [(promisedPair P hp).1,(promisedPair P hp).2]
  intro h
  have he := h (by norm_num) cut cut_pos.le
  norm_num [salary] at he

-- Even if the wage rule is allowed to be stochastic, the same initial pair
-- and the retirement rule impose a different actual profit almost surely.
theorem forcedMargin (Q : Measure Ω) [IsProbabilityMeasure Q]
    (c a : Act Ω) (h : ∀ᵐ w ∂Q, ∀ t, 0 ≤ t → c w t = ((1:ℝ)/2)^2 ∧ a w t = 0) :
    (∫ w, (∫ t in Ici (0:ℝ), Real.exp (-t) * (a w t - c w t)) ∂Q) = -(1/4) := by
  have he : (∫ w, (∫ t in Ici (0:ℝ), Real.exp (-t) * (a w t - c w t)) ∂Q) =
      ∫ _w, (∫ t in Ici (0:ℝ), Real.exp (-t) * (0 - ((1:ℝ)/2)^2)) ∂Q := by
    apply integral_congr_ae
    filter_upwards [h] with w hw
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [(hw t ht).1,(hw t ht).2]
  rw [he]
  simp only [integral_mul_right,Negative.unitPV]
  norm_num

theorem strictMenuDifference (hp : ∀ a, IsProbabilityMeasure (P a))
    (G : Negative.History Ω) :
    @primitive Ω instΩ P salary G ∧
    @J Ω instΩ P salary nilAct = -(1/2) ∧
    ¬cashAtLower salary (@U Ω instΩ P salary false nilAct) (@U Ω instΩ P salary true nilAct) :=
  ⟨@bothReports Ω instΩ P hp G,@actualMargin Ω instΩ P hp,@noRetirement Ω instΩ P hp⟩

#print axioms cut_pos
#print axioms cashRange
#print axioms cashMeasurable
#print axioms publicBoth
#print axioms halfPV
#print axioms deterministic
#print axioms best
#print axioms bothReports
#print axioms promisedPair
#print axioms actualMargin
#print axioms noRetirement
#print axioms forcedMargin
#print axioms strictMenuDifference
end Search510.SquareRoot
end

