

import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace Search525
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- prices, burn, joint, consistency: exogenous mixing is distinct from a fixed start.
abbrev State := ℝ × ℝ
abbrev Outcome := ℝ × ℝ
structure Leg where
  cap : ℝ
  upper : ℝ
  priceNow : Set ℝ
  priceNext : Set ℝ
  burn : Set ℝ
  prior : Measure State
  priceLaw : Measure ℝ
  burnLaw : Measure ℝ
  K : State → Measure Outcome

def state (l : Leg) (s : State) := s.1 ∈ l.priceNow ∧ s.2 ∈ Icc 0 l.cap
def action (l : Leg) (r a : ℝ) := max 0 (l.upper-r) ≤ a ∧ a ≤ l.cap-r
def step (s : State) (a : ℝ) (w : Outcome) : State := (w.1,s.2+a-w.2)
def validNext (l : Leg) (s : State) (a : ℝ) :=
  {w : Outcome | (step s a w).1 ∈ l.priceNext ∧ (step s a w).2 ∈ Icc 0 l.cap}

def consistent (l : Leg) : Prop :=
  IsProbabilityMeasure l.prior ∧ IsProbabilityMeasure l.priceLaw ∧
  IsProbabilityMeasure l.burnLaw ∧ (∀ᵐ s ∂l.prior, state l s) ∧
  (∀ s, state l s → IsProbabilityMeasure (l.K s) ∧
   (∀ᵐ w ∂l.K s, w.1 ∈ l.priceNext ∧ w.2 ∈ l.burn) ∧
   ∀ a, action l s.2 a → ∀ᵐ w ∂l.K s, w ∈ validNext l s a) ∧
  ∀ B : Set ℝ, MeasurableSet B →
    (∫⁻ s, l.K s {w | w.1 ∈ B} ∂l.prior) = l.priceLaw B ∧
    (∫⁻ s, l.K s {w | w.2 ∈ B} ∂l.prior) = l.burnLaw B

-- path, execution, cost: iterated integration from the observed first state.
abbrev Policy := State → ℝ
def voyage : List (Leg × Policy) → State → ℝ
 | [], _ => 0
 | (l,x)::tail, s => s.1*x s + ∫ w, voyage tail (step s (x s) w) ∂l.K s

-- candidate, terminal, bellman: infimum need not be a minimum.
def continuation (l : Leg) (u : State → ℝ) (s : State) (a : ℝ) :=
  s.1*a + ∫ w in validNext l s a, u (step s a w) ∂l.K s
def bellman (l : Leg) (u : State → ℝ) (s : State) :=
  sInf (continuation l u s '' {a | action l s.2 a})

-- Four ports, capacity 2, initial stock 0, prices 2, 1, {0,2}, 0.
-- Burns 0, {0,1}, 1. Fair joint law indexed by the pre-purchase stock at port 2.
def price (a : ℝ) (burnOne : Bool) : ℝ :=
  if a = 0 then (if burnOne then 2 else 0) else (if burnOne then 0 else 2)
def second (a : ℝ) (b : Bool) : Outcome := (price a b,if b then 1 else 0)
def fair (f : Bool → ℝ) := (f false + f true) / 2

-- Test arbitrary marginal payoff functions, not just the first moments.
theorem marginals (a : ℝ) (f g : ℝ → ℝ) :
    fair (fun b => f (second a b).1) = (f 0 + f 2)/2 ∧
    fair (fun b => g (second a b).2) = (g 0 + g 1)/2 := by
  by_cases h : a = 0 <;> simp [fair, second, price, h, add_comm]

def buy (upper r x : ℝ) := max 0 (upper-r) ≤ x ∧ x ≤ 2-r
def last (a b : ℝ) (j : Bool) := a+b-(second a j).2
def feasible (a b : ℝ) (c : State → ℝ) :=
  buy 0 0 a ∧ buy 1 a b ∧ ∀ j, buy 1 (last a b j) (c (price a j,last a b j))
def expense (a b : ℝ) (c : State → ℝ) :=
  2*a+b+fair (fun j => price a j * c (price a j,last a b j))

theorem invariant (r x : ℝ) (hr : r ∈ Icc (0:ℝ) 2)
    (hx : buy 1 r x) (j : Bool) :
    (second r j).1 ∈ Icc (0:ℝ) 2 ∧ last r x j ∈ Icc (0:ℝ) 2 := by
  obtain ⟨hh,hx⟩ := hx
  have h := (max_le_iff.mp hh).2
  cases j <;> by_cases h0 : r = 0 <;>
    simp [second, price, last, h0] <;> constructor <;> linarith

theorem lower (a b : ℝ) (c : State → ℝ) (h : feasible a b c) :
    1 < expense a b c := by
  obtain ⟨⟨ha,_⟩,⟨hb,_⟩,hc⟩ := h
  have hn := (max_le_iff.mp ha).1
  have hd := (max_le_iff.mp hb).2
  by_cases hz : a = 0
  · have h1 := (max_le_iff.mp (hc true).1).2
    simp [price, last, second, hz] at h1
    simp [expense, fair, price, last, second, hz]
    linarith
  · have h0 := (max_le_iff.mp (hc false).1).1
    simp [price, last, second, hz] at h0
    simp [expense, fair, price, last, second, hz]
    linarith [lt_of_le_of_ne hn (Ne.symm hz)]

-- Feasible policies on every state use the physical lower limit at ports 2 and 3.
def replenish (s : State) := max 0 (1-s.2)
theorem allStates (r : ℝ) (hr : r ∈ Icc (0:ℝ) 2) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    buy 0 r (max 0 (a-r)) ∧ buy 1 r (max 0 (1-r)) := by
  obtain ⟨h0,h2⟩ := hr
  obtain ⟨h3,h4⟩ := ha
  unfold buy
  exact ⟨⟨max_le (le_max_left _ _) (by linarith [le_max_right (0:ℝ) (a-r)]),
    max_le (by linarith) (by linarith)⟩,⟨le_rfl,max_le (by linarith) (by linarith)⟩⟩

theorem approach (a : ℝ) (ha : a ∈ Ioc (0:ℝ) 1) :
    feasible a (1-a) replenish ∧ expense a (1-a) replenish = 1+a := by
  obtain ⟨h0,h1⟩ := ha
  have hn : a ≠ 0 := ne_of_gt h0
  constructor
  · refine ⟨⟨max_le (by linarith) (by linarith),by linarith⟩,
      ⟨max_le (by linarith) le_rfl,by linarith⟩,?_⟩
    intro j
    have he : a + (1-a) = 1 := by ring
    cases j <;> norm_num [buy,replenish,last,second,he]
  · have he : a + (1-a) = 1 := by ring
    norm_num [expense,fair,price,last,replenish,second,he,hn] <;> ring

def values := {v : ℝ | ∃ a b c, feasible a b c ∧ v = expense a b c}
theorem unattained : IsGLB values 1 ∧ ¬ ∃ x, IsLeast values x := by
  have lo : ∀ v ∈ values, 1 < v := by
    rintro _ ⟨a,b,c,h,rfl⟩
    exact lower a b c h
  have gl : IsGLB values 1 := by
    refine ⟨fun v hv => (lo v hv).le,?_⟩
    intro x hx
    by_contra! h
    let a : ℝ := min 1 ((x-1)/2)
    have ha : a ∈ Ioc (0:ℝ) 1 := ⟨lt_min (by norm_num) (by linarith), min_le_left _ _⟩
    obtain ⟨hf,he⟩ := approach a ha
    have hh : x ≤ 1+a := hx (show 1+a ∈ values from ⟨a,1-a,replenish,hf,he.symm⟩)
    have hs : a ≤ (x-1)/2 := min_le_right _ _
    linarith
  refine ⟨gl,?_⟩
  rintro ⟨x,hx,hmin⟩
  exact not_le_of_gt (lo x hx) (gl.2 hmin)
#print axioms marginals
#print axioms invariant
#print axioms allStates
#print axioms approach
#print axioms unattained
end Search525
end

noncomputable section
namespace Search525
open MeasureTheory Set Filter

theorem nonempty (l : Leg) (s : State) (hs : state l s) :
    (∃ a, action l s.2 a) ↔ l.upper ≤ l.cap := by
  constructor
  · rintro ⟨a,hm,hu⟩
    linarith [(max_le_iff.mp hm).2]
  · intro h
    exact ⟨l.cap-s.2,max_le (by linarith [hs.2.2]) (by linarith),le_rfl⟩

-- Use the actual state-dependent kernel. Discarding off-state outcomes
-- does not change any continuation, including for a history-dependent tail.
theorem unrestricted (l : Leg) (s : State) (a : ℝ) (u : State → ℝ)
    (hl : consistent l) (hs : state l s) (ha : action l s.2 a) :
    continuation l u s a = s.1*a + ∫ w, u (step s a w) ∂l.K s := by
  have h := (hl.2.2.2.2.1 s hs).2.2 a ha
  unfold continuation
  rw [Measure.restrict_eq_self_of_ae_mem h]

def candidates (l : Leg) (u : State → ℝ) (s : State) :=
  {v | ∃ a, action l s.2 a ∧ s.1*a + (∫ w, u (step s a w) ∂l.K s) = v}
theorem allCosts (l : Leg) (s : State) (u : State → ℝ)
    (hl : consistent l) (hs : state l s) :
    continuation l u s '' {a | action l s.2 a} = candidates l u s := by
  ext v
  constructor
  · rintro ⟨a,h,rfl⟩
    exact ⟨a,h,(unrestricted l s a u hl hs h).symm⟩
  · rintro ⟨a,h,rfl⟩
    exact ⟨a,h,unrestricted l s a u hl hs h⟩
theorem optimalChoices (l : Leg) (s : State) (u : State → ℝ)
    (hl : consistent l) (hs : state l s) (hm : ∃ m, IsLeast (candidates l u s) m)
    (a : ℝ) (ha : action l s.2 a) :
    continuation l u s a = bellman l u s ↔
      IsLeast (candidates l u s) (s.1*a + ∫ w, u (step s a w) ∂l.K s) := by
  obtain ⟨m,h⟩ := hm
  unfold bellman
  rw [allCosts l s u hl hs,unrestricted l s a u hl hs ha,h.csInf_eq]
  exact ⟨fun e => e.symm ▸ h,fun g => g.unique h⟩

def legal : List (Leg × Policy) → State → Prop
  | [], _ => True
  | (l,x)::xs,s => consistent l ∧ state l s ∧ (∀ z, state l z → action l z.2 (x z)) ∧
      (∀ᵐ w ∂l.K s, legal xs (step s (x s) w))
def restricted : List (Leg × Policy) → State → ℝ
  | [], _ => 0
  | (l,x)::xs,s => continuation l (restricted xs) s (x s)
theorem everyVoyage (xs : List (Leg × Policy)) (s : State) (h : legal xs s) :
    restricted xs s = voyage xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons hd xs ih =>
    obtain ⟨l,x⟩ := hd
    rw [legal] at h
    rw [restricted,voyage,unrestricted _ _ _ _ h.1 h.2.1 (h.2.2.1 s h.2.1)]
    exact congrArg (s.1*x s + ·) (integral_congr_ae (h.2.2.2.mono fun w hw => ih _ hw))
#print axioms nonempty
#print axioms unrestricted
#print axioms allCosts
#print axioms optimalChoices
#print axioms everyVoyage
end Search525
end
noncomputable section
namespace Search525
open MeasureTheory Set Filter

-- Station coordinates including the cost-free terminal station.
structure Port where
  low : ℝ
  high : ℝ
  law : Measure ℝ
def portOK (p : Port) :=
  p.low ≤ p.high ∧ IsProbabilityMeasure p.law ∧ (∀ᵐ x ∂p.law, x ∈ Icc p.low p.high) ∧
  (∫ x, x ∂p.law) ∈ Icc p.low p.high
def atPort (p : Port) (V : ℝ) (s : State) := s.1 ∈ Icc p.low p.high ∧ s.2 ∈ Icc 0 V
def start (p : Port) (V : ℝ) (s : State) :=
  atPort p V s ∧ ∀ r : ℝ, 0 < r → 0 < p.law (Ioo (s.1-r) (s.1+r))
structure Segment where
  info : Leg
  dest : Port
  lb : ℝ

def route (V : ℝ) : Port → List Segment → Prop
 | p, [] => portOK p
 | p, e::es => portOK p ∧ e.info.cap = V ∧ e.info.priceNow = Icc p.low p.high ∧
    e.info.priceNext = Icc e.dest.low e.dest.high ∧ e.info.priceLaw = e.dest.law ∧
    e.lb ≤ e.info.upper ∧ e.info.burn = Icc e.lb e.info.upper ∧
    consistent e.info ∧ route V e.dest es

-- Reference policy stores the purchase, the feasibility checks also bound
-- departure inventory. All admissibility tests apply on the entire state space.
def purchase (V : ℝ) : Port → List Segment → List Policy → Prop
 | _,[],[] => True
 | p,e::es,f::fs => (∀ s, atPort p V s → 0 ≤ f s ∧ e.info.upper ≤ s.2 + f s ∧
    s.2 + f s ≤ V) ∧ purchase V e.dest es fs
 | _,_,_ => False
def rawActions : List Segment → List Policy → Prop
 | [],[] => True
 | e::es,f::fs => (∀ s, state e.info s → action e.info s.2 (f s)) ∧ rawActions es fs
 | _,_ => False
def itinerary (es : List Segment) (fs : List Policy) := (es.map Segment.info).zip fs

theorem actionEquivalence (V : ℝ) (p : Port) (es : List Segment) (fs : List Policy)
    (h : route V p es) : purchase V p es fs ↔ rawActions es fs := by
  induction es generalizing p fs with
  | nil => cases fs <;> simp [purchase,rawActions]
  | cons e es ih =>
    rw [route] at h
    obtain ⟨_,hv,hn,_,_,_,_,_,ht⟩ := h
    cases fs with
    | nil => simp [purchase,rawActions]
    | cons f fs =>
      rw [purchase,rawActions,ih e.dest fs ht]
      apply and_congr_left
      intro _
      simp only [atPort,state,hn,hv,action,max_le_iff]
      constructor
      · intro h0 s hs
        obtain ⟨ha,hb,hc⟩ := h0 s hs
        exact ⟨⟨ha,by linarith⟩,by linarith⟩
      · intro h0 s hs
        obtain ⟨⟨ha,hb⟩,hc⟩ := h0 s hs
        exact ⟨ha,by linarith,by linarith⟩

theorem reachable (V : ℝ) (p : Port) (es : List Segment) (fs : List Policy)
    (h : route V p es) (a : rawActions es fs) (s : State) (hs : atPort p V s) :
    legal (itinerary es fs) s := by
  induction es generalizing p fs s with
  | nil => cases fs <;> simp [itinerary,legal]
  | cons e es ih =>
    rw [route] at h
    obtain ⟨_,hv,hn,hp,_,_,_,hc,ht⟩ := h
    cases fs with
    | nil => exact False.elim a
    | cons f fs =>
      rw [rawActions] at a
      have st : state e.info s := by simpa [state,hv,hn,atPort] using hs
      have safe := (hc.2.2.2.2.1 s st).2.2 _ (a.1 _ st)
      change legal ((e.info,f)::itinerary es fs) s
      rw [legal]
      refine ⟨hc,st,a.1,safe.mono fun w hw => ih e.dest fs ht a.2 _ ?_⟩
      simpa [validNext,atPort,hp,hv] using hw

-- Totality of every actual integral is checked on both expressions, so
-- Bochner's default value outside its domain cannot be used to gain a policy.
def definedAt : List (Leg × Policy) → State → Prop
 | [],_ => True
 | (l,x)::xs,s => Integrable (fun w => voyage xs (step s (x s) w)) (l.K s) ∧
    (∀ᵐ w ∂l.K s, definedAt xs (step s (x s) w))
def definedOn : List (Leg × Policy) → State → Prop
 | [],_ => True
 | (l,x)::xs,s => IntegrableOn (fun w => restricted xs (step s (x s) w))
     (validNext l s (x s)) (l.K s) ∧ (∀ᵐ w ∂l.K s, definedOn xs (step s (x s) w))
theorem sameDomain (xs : List (Leg × Policy)) (s : State) (h : legal xs s) :
    definedAt xs s ↔ definedOn xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons hd xs ih =>
    obtain ⟨l,x⟩ := hd
    rw [legal] at h
    obtain ⟨hc,hs,hx,ht⟩ := h
    have safe := (hc.2.2.2.2.1 s hs).2.2 _ (hx _ hs)
    rw [definedAt,definedOn,IntegrableOn,Measure.restrict_eq_self_of_ae_mem safe]
    apply and_congr
    · exact integrable_congr (ht.mono fun w hw => (everyVoyage xs _ hw).symm)
    · constructor
      · exact fun hh => (ht.and hh).mono fun w hw => (ih _ hw.1).mp hw.2
      · exact fun hh => (ht.and hh).mono fun w hw => (ih _ hw.1).mpr hw.2

theorem fullGraph (V : ℝ) (p : Port) (es : List Segment) (s : State)
    (h : route V p es) (hs : start p V s) (fs : List Policy) (v : ℝ) :
    (purchase V p es fs ∧ definedAt (itinerary es fs) s ∧ voyage (itinerary es fs) s = v) ↔
    (rawActions es fs ∧ definedOn (itinerary es fs) s ∧ restricted (itinerary es fs) s = v) := by
  rw [actionEquivalence V p es fs h]
  by_cases hf : rawActions es fs
  · have g := reachable _ _ _ _ h hf s hs.1
    rw [sameDomain _ _ g,everyVoyage _ _ g]
  · simp [hf]

theorem allPorts (V : ℝ) (p : Port) (es : List Segment) (s : State)
    (h : route V p es) (hs : start p V s) :
    {v | ∃ fs, purchase V p es fs ∧ definedAt (itinerary es fs) s ∧
        voyage (itinerary es fs) s = v} =
    {v | ∃ fs, rawActions es fs ∧ definedOn (itinerary es fs) s ∧
        restricted (itinerary es fs) s = v} := by
  ext v
  exact exists_congr fun fs => fullGraph V p es s h hs fs v
#print axioms actionEquivalence
#print axioms reachable
#print axioms sameDomain
#print axioms fullGraph
#print axioms allPorts
end Search525
end
noncomputable section
namespace Search525
open Set MeasureTheory
-- Use total policies on all states. Every policy, even one that cannot be
-- expressed by a replenishment target, incurs strictly more than one.
def possible26 (f g h : Policy) :=
    (∀ p r : ℝ, r ∈ Icc (0:ℝ) 2 → buy 0 r (f (p,r))) ∧
    (∀ p r : ℝ, r ∈ Icc (0:ℝ) 2 → buy 1 r (g (p,r))) ∧
    (∀ p r : ℝ, r ∈ Icc (0:ℝ) 2 → buy 1 r (h (p,r))) ∧
    Measurable f ∧ Measurable g ∧ Measurable h
def charges26 := {v : ℝ | ∃ f g h, possible26 f g h ∧
    expense (f (2,0)) (g (1,f (2,0))) h = v}
theorem lower26 : ∀ v ∈ charges26, 1 < v := by
  rintro v ⟨f,g,h,⟨hf,hg,hh,_⟩,rfl⟩
  have ha := hf 2 0 (by norm_num)
  have hi : f (2,0) ∈ Icc (0:ℝ) 2 := by
    simpa [buy] using ha
  have hb := hg 1 _ hi
  apply lower
  refine ⟨ha,hb,fun b => hh _ _ (invariant _ _ hi hb b).2⟩

theorem allStateApproach26 (a : ℝ) (ha : a ∈ Ioc (0:ℝ) 1) :
    1+a ∈ charges26 := by
  have hl : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,ha.2⟩
  let f : Policy := fun s => max 0 (a-s.2)
  have hf : Measurable f := (continuous_const.max (continuous_const.sub continuous_snd)).measurable
  have hr : Measurable replenish :=
    (continuous_const.max (continuous_const.sub continuous_snd)).measurable
  have he : f (2,0) = a := by simp [f,ha.1.le]
  have hh : replenish (1,a) = 1-a := max_eq_right (sub_nonneg.mpr ha.2)
  refine ⟨f,replenish,replenish,⟨fun _ _ h => (allStates _ h a hl).1,
    fun _ _ h => (allStates _ h a hl).2,fun _ _ h => (allStates _ h a hl).2,hf,hr,hr⟩,?_⟩
  rw [he,hh]
  exact (approach a ha).2

theorem noPolicyMin26 : sInf charges26 = 1 ∧ ¬ ∃ v, IsLeast charges26 v := by
  have gl : IsGLB charges26 1 := by
    refine ⟨fun v hv => (lower26 v hv).le,?_⟩
    intro x hx
    by_contra! h
    let a := min 1 ((x-1)/2)
    have ha : a ∈ Ioc (0:ℝ) 1 := ⟨lt_min (by norm_num) (by linarith),min_le_left _ _⟩
    have h1 : x ≤ 1+a := hx (allStateApproach26 a ha)
    have h2 : a ≤ (x-1)/2 := min_le_right _ _
    linarith
  refine ⟨gl.csInf_eq ⟨_,allStateApproach26 1 (by norm_num)⟩,?_⟩
  rintro ⟨x,hx,hm⟩
  exact (lower26 x hx).not_le (gl.2 hm)
#print axioms lower26
#print axioms allStateApproach26
#print axioms noPolicyMin26
end Search525
end
