import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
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
-- import Mathlib.Analysis.SpecialFunctions.Integrals
-- import Mathlib.MeasureTheory.Integral.SetIntegral
-- import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory
namespace WorkStart
/-- Single deterministic start at time one, one scheduled switch. A history records the
    two elapsed times, the phase (including the start itself), and the
    number of subsequent rewarded arrivals. Enough for all state terms
    and integrals evaluated by this contract. -/
inductive Phase where
  | waiting | starting | working
  deriving DecidableEq
structure Hist where
  phase : Phase
  idle : ℝ
  active : ℝ
  hits : Nat
  jump : Bool
  hi : 0 ≤ idle
  ha : 0 ≤ active

def zero : Hist := ⟨.waiting,0,0,0,false,le_rfl,le_rfl⟩
def start : Hist := ⟨.starting,1,0,0,false,by norm_num,le_rfl⟩
def work : Hist := ⟨.working,1,1,0,false,by norm_num,by norm_num⟩
def pre (h : Hist) := h.phase = Phase.working
def post (h : Hist) := h.phase ≠ Phase.waiting
def gain (h : Hist) : ℝ := if pre h then 1 else 0
def schedule (h : Hist) : Nat := if post h then 1 else 0
def flow (h : Hist) : ℝ := if post h then 1 else 2
def pay (h : Hist) : ℝ := 2*h.idle + h.active + h.hits
def lump (h : Hist) : ℝ := if h.jump then gain h else 0

/-- For a switch at T and unit discount, exposure is exp(-T).
    The discounted count of rewarded arrivals is Z. Linearity and the
    Poisson compensator give E Z = 2 E exposure at compliance.
    The same calculation for any effort uses intensity 1 + effort. -/
structure Counts (Ω : Type) where
  exposure : Ω → ℝ
  bonuses : Ω → ℝ
  earlier : Ω → ℝ
  mean : (Ω → ℝ) → ℝ
  const : ∀ a, mean (fun _ => a) = a
  centered : mean (fun w => 2 - exposure w + bonuses w - exposure w) =
    2 - mean exposure + mean bonuses - mean exposure
  compensation : mean bonuses = 2 * mean exposure

theorem deviation (exposure effort bonus : ℝ) (comp : bonus = exposure + effort) :
    2 - exposure + bonus - effort = 2 := by linarith
theorem indifferent (u v a b c : ℝ) (hu : a = c+u) (hv : b = c+v) :
    2 - c + a - u = 2 - c + b - v := by
  rw [deviation c u a hu, deviation c v b hv]

def p (Ω : Type) : GParam := ⟨Hist, Ω⟩
def plan (Ω : Type) : GPlan (p Ω) := ⟨pay, schedule, fun _ => 0⟩
/-- Summary-clock implementation for the public input primitives on this
    contract. Time-integrands here are phase-constant. Arrival-integrands
    here vanish before the start. Other inputs are not used by the witness.
    This is a proof about the public contract graph, not a formal
    construction of a filtered Poisson space. -/
def data {Ω : Type} (m : Counts Ω) : GInput (p Ω) where
  mu := 2
  baseRate := 1
  revenue := 3
  effort := 1
  operating := 1
  setup := 1
  rate := 1
  rho := 1
  cap := 100
  predictable := fun f => ∀ h k, (pre h ↔ pre k) → f h = f k
  integrableRate := fun f => ∀ h, 0 ≤ f h ∧ f h ≤ 1
  counting := fun f => ∀ h k, (post h → post k) → f h ≤ f k
  paymentProcess := fun f => ∀ h k, h.idle ≤ k.idle → h.active ≤ k.active → h.hits ≤ k.hits → f h ≤ f k
  flow := fun _ => flow
  impulse := fun _ => lump
  initial := fun _ => zero
  before := fun _ _ => pre
  after := fun _ _ => post
  switches := fun a _ h => a h
  priorPromise := fun _ _ _ _ => 2
  promise := fun _ _ _ _ => 2
  arrivalGain := fun _ _ _ => gain
  switchLoss := fun _ _ _ _ => 0
  timeIntegral := fun f h => h.idle * f zero + h.active * f work
  arrivalIntegral := fun f h => (h.hits:ℝ) * f work
  switchIntegral := fun _ _ => 0
  discountedCount := fun _ w => m.earlier w + m.bonuses w
  discountedPayments := fun _ _ w => 2 - m.exposure w + m.bonuses w
  discountedTime := fun _ f w => (1-m.exposure w)*f zero + m.exposure w*f work
  discountedChanges := fun _ f w => m.exposure w * f start
  expect := fun _ _ => m.mean

theorem accept {Ω : Type} (m : Counts Ω) : (gold (p Ω)).accepts (data m) := by
  norm_num [gold,WholeReference.model,data]

theorem payMono (h k : Hist) (hi : h.idle ≤ k.idle) (ha : h.active ≤ k.active)
    (hn : h.hits ≤ k.hits) : pay h ≤ pay k := by
  have le : (h.hits:ℝ) ≤ k.hits := Nat.cast_le.mpr hn
  unfold pay
  linarith

theorem submitOK {Ω : Type} [Nonempty Ω] (m : Counts Ω) :
    (submitted (p Ω)).feasible (data m) (plan Ω) := by
  simp only [submitted,data,plan]
  refine ⟨⟨payMono,?_,?_,?_,?_⟩,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_⟩

  · intro h k hk
    unfold schedule
    split_ifs <;> simp_all
  · intros; trivial
  · intro h; norm_num
  · intro h; exact le_rfl
  · intro h
    refine ⟨le_rfl,?_⟩
    by_cases e : post h
    · exact ⟨fun _ => ⟨0,by simp [schedule,e]⟩,fun _ => e⟩
    · exact ⟨fun h' => (e h').elim,by rintro ⟨k,hk⟩; simp [schedule,e] at hk⟩
  · intro h
    refine ⟨?_,?_,?_⟩
    · unfold lump gain
      split_ifs <;> norm_num
    · unfold flow
      split_ifs <;> norm_num
    · unfold pay
      exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) h.hi) h.ha) (Nat.cast_nonneg _)
  · have center := m.centered
    rw [m.compensation] at center
    simp [lump,zero,post,work,m.const]
    exact (m.const 2).trans (center.trans (by ring)).symm
  · intro h k hk
    simp only [gain,hk]
  · intros; trivial
  · intro h
    refine ⟨Classical.choice (inferInstance : Nonempty Ω),?_⟩
    simp [pay,zero,gain,pre,work]
    ring
  · intro h
    norm_num [lump,zero]
    have h₀ : (0:ℝ) ≤ 2 ∧ (2:ℝ) ≤ 100 := by norm_num
    exact ⟨h₀.1.trans_eq (m.const 2).symm, (m.const 2).trans_le h₀.2⟩
  · intro h _
    unfold gain
    split <;> norm_num
  · intro h he
    norm_num [gain,he]

/-- The current-state local constraint alone forbids this plan. -/
theorem failIC {Ω : Type} (m : Counts Ω) :
    ¬ (gold (p Ω)).feasible (data m) (plan Ω) := by
  intro h
  have ic := h.2.2.2.2.2.2.2.2.1 start
  norm_num [data,plan,post,pre,gain,start] at ic

theorem separated {Ω : Type} [Nonempty Ω] (m : Counts Ω) :
    PlanGraph.Reachable (submitted (p Ω)) (data m) (plan Ω) ((submitted (p Ω)).value (data m) (plan Ω)) ∧
    ∀ v, ¬ PlanGraph.Reachable (gold (p Ω)) (data m) (plan Ω) v := by
  refine ⟨⟨_,submitOK m,rfl,rfl⟩,?_⟩
  rintro v ⟨x,hx,hp,_⟩
  change x = plan Ω at hp
  rw [hp] at hx
  exact failIC m hx



/-- The archived reference needs the jump dS while the submission
    uses the running count S. At the planned deterministic start
    the two coincide; after it they are different. -/
def jumpData {Ω : Type} (m : Counts Ω) : GInput (p Ω) :=
  {data m with switches := fun _ _ h => if h.phase = Phase.starting then 1 else 0}

theorem separateCorrected {Ω : Type} [Nonempty Ω] (m : Counts Ω) :
    (submitted (p Ω)).feasible (data m) (plan Ω) ∧
    (gold (p Ω)).accepts (jumpData m) ∧
    (∀ v, ¬ PlanGraph.Reachable (gold (p Ω)) (jumpData m) (plan Ω) v) ∧
    (gold (p Ω)).value (jumpData m) (plan Ω) = (gold (p Ω)).value (data m) (plan Ω) := by
  refine ⟨submitOK m,accept m,?_,rfl⟩
  rintro v ⟨x,h,hp,_⟩
  change x = plan Ω at hp
  rw [hp] at h
  have ic := h.2.2.2.2.2.2.2.2.1 start
  norm_num [data,jumpData,plan,post,pre,gain,start] at ic

theorem jumpLaw {Ω : Type} (m : Counts Ω) (h : Hist) :
    let d := jumpData m
    let x := plan Ω
    d.switches x.planned x.intensity h ≤ 1 ∧
      ((d.after x.planned x.intensity h ≠ d.before x.planned x.intensity h) ↔
        d.switches x.planned x.intensity h = 1) := by
  cases e : h.phase <;> simp [jumpData,data,plan,post,pre,e]

/-- Either clock convention can be pulled back to real histories.
    One planned start at t=1. N counts only events strictly later
    than time 1. Payment at t=1 has no arrival bonus. -/
def atTime (t : ℝ) (n : Nat) (jump : Bool) : Hist :=
  ⟨if t < 1 then .waiting else if t = 1 then .starting else .working,
    max 0 (min t 1),max 0 (t-1),if 1 < t then n else 0,jump,le_max_left _ _,le_max_left _ _⟩

theorem clockLaws (t : ℝ) (n : Nat) (j : Bool) :
    let x := atTime t n j
    (pre x ↔ 1 < t) ∧ (post x ↔ 1 ≤ t) ∧
    (schedule x = if 1 ≤ t then 1 else 0) ∧
    (gain x = if 1 < t then 1 else 0) ∧
    ((post x → gain x ≥ 1) ↔ t ≠ 1) ∧
    (pre x → gain x ≥ 1) := by
  rcases lt_trichotomy t 1 with h|rfl|h
  · simp [pre,post,gain,schedule,atTime,h,h.ne,not_lt.mpr h.le,not_le.mpr h]
  · simp [pre,post,gain,schedule,atTime]
  · simp [pre,post,gain,schedule,atTime,h,h.le,h.ne',not_lt.mpr h.le]

/-- The start mark is zero because the arrival payment depends on
    the phase just before the arrival, not the phase after it. -/
theorem noBonusAtStart (n : Nat) :
    pay (atTime 1 n true) = pay (atTime 1 0 false) ∧
      gain (atTime 1 n true) = 0 ∧ post (atTime 1 n true) := by
  simp [pay,atTime,gain,pre,post]

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
/-- The compliant discounted post-start count Z can be any integrable
    random variable satisfying the discounted counting compensator.
    This proof never replaces the expectation with a one-sample law. -/
def actual (Z preZ : Ω → ℝ) (iZ : Integrable Z μ)
    (comp : (∫ w, Z w ∂μ) = 2 * Real.exp (-1)) : Counts Ω where
  exposure := fun _ => Real.exp (-1)
  bonuses := Z
  earlier := preZ
  mean := fun f => ∫ w, f w ∂μ
  const := fun a => by simp
  centered := by
    have hs : Integrable (fun w => 2 - Real.exp (-1) + Z w) μ := (integrable_const _).add iZ
    dsimp only
    rw [integral_sub hs (integrable_const (Real.exp (-1))),
        integral_add (integrable_const _) iZ]
    simp
  compensation := by simpa using comp
end WorkStart

open WorkStart
theorem effective {Ω : Type} [MeasurableSpace Ω] [Nonempty Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z preZ : Ω → ℝ) (iZ : Integrable Z μ) (comp : (∫ w, Z w ∂μ) = 2 * Real.exp (-1)) :
    let m := actual μ Z preZ iZ comp
    (gold (p Ω)).accepts (data m) ∧
    (submitted (p Ω)).feasible (data m) (plan Ω) ∧
    (∀ v, ¬ PlanGraph.Reachable (gold (p Ω)) (data m) (plan Ω) v) ∧
    (∀ v, ¬ PlanGraph.Reachable (gold (p Ω)) (jumpData m) (plan Ω) v) ∧
    (∀ t n j, (post (atTime t n j) → gain (atTime t n j) ≥ 1) ↔ t ≠ 1) ∧
    (∀ u v a b c : ℝ, a = c+u → b = c+v → 2-c+a-u = 2-c+b-v) := by
  intro m
  exact ⟨accept m,submitOK m,(separated m).2,(separateCorrected m).2.2.1,
    fun t n j => (clockLaws t n j).2.2.2.2.1,indifferent⟩
namespace FirstHit
open WholeReference
set_option maxHeartbeats 1700000
inductive Mode where
 | waiting | hire | work | stop | retired
 deriving DecidableEq
structure H where
 mode : Mode
 a : ℝ
 b : ℝ
 c : ℝ
 ha : 0 ≤ a
 hb : 0 ≤ b
 hc : 0 ≤ c
def atM (m : Mode) : H := ⟨m,0,0,0,le_rfl,le_rfl,le_rfl⟩
def before (h : H) := h.mode = .work ∨ h.mode = .stop
def after (h : H) := h.mode = .work ∨ h.mode = .hire
def cost (h : H) : ℝ := 2*h.a+h.b+3*h.c
def count (h : H) : Nat := if h.mode = .waiting then 0 else if after h then 1 else 2
def pay (h : H) : ℝ := if h.mode = .waiting then 2 else if after h then 1 else 3
def promised (h : H) : ℝ := if count h=2 then 3 else 2
def prior (h : H) : ℝ := if h.mode = .retired then 3 else 2
def mark (h : H) : ℝ := if before h then 1 else 0
def pathTime (f : H → ℝ) (h : H) :=
  h.a*f (atM .waiting)+h.b*f (atM .work)+h.c*f (atM .retired)
def events (f : H → ℝ) (h : H) := (if count h=0 then 0 else f (atM .hire)) +
  (if count h=2 then f (atM .stop) else 0)
-- First discount U has density 1. Second waiting-time discount V has
-- density 2v, independent of U. The remaining count has conditional mean UV.
abbrev sample := ℝ × ℝ
def avg (f : sample → ℝ) := ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, 2*v*f (u,v)
def par : GParam := ⟨H,sample⟩
def plan : GPlan par := ⟨cost,count,fun _ => 0⟩
def d : GInput par where
  mu := 2
  baseRate := 1
  revenue := 3
  effort := 1
  operating := 1
  setup := 1
  rate := 1
  rho := 1
  cap := 100
  predictable := fun f => ∀ h k, (before h ↔ before k) → f h = f k
  integrableRate := fun f => ∀ h,0 ≤ f h ∧ f h ≤ 1
  counting := fun g => ∀ h k,count h ≤ count k → g h ≤ g k
  paymentProcess := fun g => ∀ h k,h.a ≤ k.a → h.b ≤ k.b → h.c ≤ k.c → g h ≤ g k
  flow := fun _ => pay
  impulse := fun _ _ => 0
  initial := fun _ => atM .waiting
  before := fun _ _ => before
  after := fun _ _ => after
  switches := fun g _ => g
  priorPromise := fun _ _ _ => prior
  promise := fun _ _ _ => promised
  arrivalGain := fun _ _ _ => mark
  switchLoss := fun _ _ _ _ => 0
  timeIntegral := pathTime
  arrivalIntegral := events
  switchIntegral := fun _ _ => 0
  discountedCount := fun _ z => z.1 + z.1*z.2 + z.1*z.2
  discountedPayments := fun _ _ z => 2*(1-z.1)+(z.1-z.1*z.2)+3*(z.1*z.2)
  discountedTime := fun _ f z => (1-z.1)*f (atM .waiting)+(z.1-z.1*z.2)*f (atM .work)+z.1*z.2*f (atM .retired)
  discountedChanges := fun _ f z => z.1*f (atM .hire)+z.1*z.2*f (atM .stop)
  expect := fun _ _ => avg
theorem avgPoly (a b c : ℝ) : avg (fun z => a+b*z.1+c*(z.1*z.2))=a+b/2+c/3 := by
  have inner (u : ℝ) : (∫ v in (0:ℝ)..1,2*v*(a+b*u+c*(u*v))) = (a+b*u)+(2*c/3)*u := by
    have e : (fun v : ℝ => 2*v*(a+b*u+c*(u*v))) = fun v => (2*(a+b*u))*v+(2*c*u)*v^2 := by
      funext v;ring
    rw [e,intervalIntegral.integral_add,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      integral_id,integral_pow]
    · norm_num;ring
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · exact (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  unfold avg;dsimp only
  simp_rw [inner]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add,intervalIntegral.integral_const_mul,
     intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const]
  · norm_num;ring
  · exact continuous_const.intervalIntegrable _ _
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  · exact (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
theorem ac (a : ℝ) : avg (fun _ => a)=a := by simpa using avgPoly a 0 0
theorem survival (t : ℝ) :
   (∫ _u in (0:ℝ)..Real.exp (-t), (1:ℝ))=Real.exp (-t) ∧
   (∫ v in (0:ℝ)..Real.exp (-t), 2*v)=Real.exp (-(2*t)) := by
  constructor
  · simp
  · rw [intervalIntegral.integral_const_mul,integral_id,show -(2*t)=(-t)+(-t) by ring,Real.exp_add];ring
theorem enterPositive : avg (fun z => z.1) = 1/2 ∧ 0<avg (fun z => z.1) := by
  have a : avg (fun z => z.1) = 1/2 := by simpa using avgPoly 0 1 0
  exact ⟨a,by rw [a];norm_num⟩
-- For any predictable effort, A and B are expected discounts of the
-- first and second arrivals, U the discounted time actually exerting effort.
-- Applying the arrival compensator between the two stopping times gives
-- B=(A-B)+U. No other property of that deviation is used.
theorem arbitraryEffort (A B U : ℝ) (hazard : B=(A-B)+U) :
   2*(1-A)+(A-B)+3*B-U=2 := by linarith
theorem jumpValues (h : H) :
   promised h = prior h + (if h.mode = .hire ∨ h.mode = .stop then mark h else 0) ∧
   (before h → 1≤mark h) ∧ (after h → 1≤mark h) = (h.mode ≠ .hire) := by
  cases h with
  | mk m a b c ha hb hc => cases m <;> norm_num [promised,prior,count,after,before,mark]
theorem submit : (submitted par).feasible d plan := by
  simp only [submitted,plan,d]
  refine ⟨⟨?_,fun _ _ e => e,?_,fun _ => ⟨le_rfl,zero_le_one⟩,fun _ => le_rfl⟩,
    ?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro h k ha hb hc;unfold cost;linarith
  · intros;trivial
  · intro h;refine ⟨le_rfl,?_⟩
    by_cases e : after h
    · have g : h.mode≠.waiting := by rcases e with e|e <;> simp [e]
      exact ⟨fun _ => ⟨0,by simp [count,e,g]⟩,fun _ => e⟩
    · by_cases q : h.mode=.waiting <;> simp [count,e,q] <;> omega
  · intro h
    refine ⟨le_rfl,?_,?_⟩
    · unfold pay;split_ifs <;> norm_num
    · unfold cost;linarith [h.ha,h.hb,h.hc]
  · have w := avgPoly 2 (-2) 3
    norm_num [atM,after,promised,count,ac]
    convert w.symm using 1
    · norm_num;exact ac 2
    · apply congrArg avg;funext z;ring
  · intro h k e;simp [mark,e]
  · intros;trivial
  · intro h;refine ⟨(0,0),?_⟩
    cases h with
    | mk m a b c ha hb hc =>
      cases m <;> norm_num [atM,mark,promised,prior,before,after,count,cost,pathTime,events] <;> ring
  · intro h;unfold promised;split <;> norm_num [atM,count,ac] <;>
      exact ⟨(show (0:ℝ) ≤ 2 by norm_num).trans_eq (ac 2).symm,(ac 2).trans_le (by norm_num)⟩
  · intro h _;unfold prior mark;split_ifs <;> norm_num
  · intro h e;norm_num [mark,e]
theorem lost : ¬(gold par).feasible d plan := by
  intro h
  have ic := h.2.2.2.2.2.2.2.2.1 (atM .hire)
  norm_num [d,plan,mark,after,before,atM] at ic
-- The observation of a jump at which employment starts has positive
-- discounted mass. It is not a counterfactual event at time zero.
def triggered (n : Nat) (jump : Bool) : Mode :=
   if n=0 then (if jump then .hire else .waiting)
   else if n=1 then (if jump then .stop else .work) else .retired
theorem timeline (n : Nat) (j : Bool) :
    let h := atM (triggered n j)
    (before h ↔ n=1) ∧ (after h ↔ n+(if j then 1 else 0)=1) ∧
    count h = min 2 (n + if j then 1 else 0) ∧
    (h.mode = .hire ↔ n=0 ∧ j=true) ∧
    (promised h = prior h + (if j then mark h else 0)) := by
  by_cases eq : n=0
  · subst n;cases j <;> norm_num [atM,triggered,before,after,mark,prior,promised,count]
  by_cases e : n=1
  · subst n;cases j <;> norm_num [atM,triggered,before,after,mark,prior,promised,count]
  cases j <;> norm_num [atM,triggered,eq,e,before,after,mark,prior,promised,count] <;> omega
theorem printedFailure : (gold par).accepts d ∧
   (submitted par).feasible d plan ∧
   (∀ v,¬ PlanGraph.Reachable (gold par) d plan v) ∧
   ¬(∀ h,after h → mark h ≥ 1) ∧
   0 < avg (fun z => z.1) := by
  refine ⟨by norm_num [gold,WholeReference.model,d],submit,?_,?_,enterPositive.2⟩
  · rintro v ⟨x,h,e,_⟩;change x=plan at e;subst x;exact lost h
  · intro h;have r := h (atM .hire);norm_num [atM,after,mark,before] at r
theorem uniqueMark (v₀ v₁ bonus : ℝ) (start : v₀=2) (hire : v₁=2)
    (branch : bonus=v₁-v₀) : bonus<1 := by linarith
theorem flowValue (ε : ℝ) :
   (2:ℝ)+1*(2-2)=2 ∧ (1-ε)+(1+ε)*(3-2)=2 ∧ (3:ℝ)+1*(3-3)=3 := by
  exact ⟨by norm_num,by ring,by norm_num⟩
-- Work under the first and second arrival clocks. All pre- and post-
-- event utility equations depend only on discounted time in each state.
theorem conditional (A B D : ℝ) (h : B=(A-B)+D) :
    (1-A)*2 + ((A-B)-D) + 3*B=2 ∧
    ((A-B)-D) + 3*B=2*A ∧ (1-B)*3 + 3*B=3 := by
  exact ⟨by linarith,by linarith,by ring⟩
theorem clocks :
    avg (fun z => z.1*z.2)=1/3 ∧
    avg (fun z => z.1*z.2)=2*avg (fun z => z.1-z.1*z.2) ∧
    avg (fun z => z.1)=avg (fun z => 1-z.1) := by
  have h : avg (fun z => z.1*z.2)=1/3 := by simpa using avgPoly 0 0 1
  have h' : avg (fun z => z.1-z.1*z.2)=1/2-1/3 := by
    convert avgPoly 0 1 (-1) using 1
    · apply congrArg avg;funext z;ring
    · ring
  have h'' : avg (fun z => 1-z.1)=1-1/2 := by
    convert avgPoly 1 (-1) 0 using 1
    · apply congrArg avg;funext z;ring
    · ring
  rw [h,h',h'',enterPositive.1];norm_num
def delta (h : H) : Nat := if h.mode=.hire ∨ h.mode=.stop then 1 else 0
def jumpD : GInput par := {d with switches := fun _ _ => delta}
theorem publicAlternative : (gold par).accepts jumpD ∧
    (∀ h,(delta h ≤ 1 ∧ (after h ≠ before h ↔ delta h=1))) ∧
    (∀ v,¬PlanGraph.Reachable (gold par) jumpD plan v) := by
  refine ⟨by norm_num [gold,WholeReference.model,jumpD,d],?_,?_⟩
  · rintro ⟨m,a,b,c,_,_,_⟩;cases m <;> simp [delta,after,before]
  · rintro v ⟨x,h,e,_⟩;change x=plan at e;subst x
    have ic := h.2.2.2.2.2.2.2.2.1 (atM .hire)
    norm_num [jumpD,d,plan,mark,after,before,atM] at ic
theorem value : (submitted par).value d plan = 5/6 := by
  convert avgPoly (-2) 3 4 using 1
  · dsimp only [submitted,d,plan]
    apply congrArg avg;funext z;norm_num [atM,before,after];ring
  · norm_num
end FirstHit
end
#print axioms WorkStart.noBonusAtStart
#print axioms WorkStart.clockLaws
#print axioms WorkStart.jumpLaw
#print axioms WorkStart.separateCorrected
#print axioms effective

#print axioms FirstHit.submit
#print axioms FirstHit.lost
#print axioms FirstHit.survival
#print axioms FirstHit.arbitraryEffort
#print axioms FirstHit.jumpValues

#print axioms FirstHit.printedFailure
#print axioms FirstHit.timeline
#print axioms FirstHit.uniqueMark
#print axioms FirstHit.flowValue
#print axioms FirstHit.clocks
#print axioms FirstHit.publicAlternative
#print axioms FirstHit.value


-- Require the full proposition on this run’s reference and submitted terms.
theorem R10CheckedClaim : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have e := FirstHit.printedFailure
  refine PlanGraph.candOnly (a:=gold FirstHit.par) (b:=submitted FirstHit.par)
    FirstHit.d FirstHit.plan e.1 e.2.1 ?_ (h FirstHit.par)
  exact e.2.2.1 _
#print axioms R10CheckedClaim
