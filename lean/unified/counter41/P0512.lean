import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PlanGraph
import Submission
namespace Hire41
open WholeReference Real MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6400
open Classical
attribute [local instance] Classical.propDecidable

-- The arrival rate is 1 while waiting, 2 under effort. Random hiring has
-- rate 1 until the first switch and 0 afterwards. Both discount rates are 1.
-- Independent clocks (so no simultaneous jumps) are a permitted realization.
def time : Measure ℝ := volume.restrict (Ioi 0)
def decay (b t : ℝ) := Real.exp (-(b*t))
theorem mass {b : ℝ} (hb : 0 < b) : (∫ t, decay b t ∂time) = 1/b := by
  have v := integral_comp_mul_left_Ioi (fun t : ℝ => Real.exp (-t)) 0 hb
  rw [mul_zero,integral_exp_neg_Ioi_zero] at v
  simpa [time,decay,one_div] using v
theorem finite {b : ℝ} (hb : 0 < b) : Integrable (decay b) time := by
  by_contra bad
  exact (one_div_pos.mpr hb).ne (by rw [← mass hb,integral_undef bad])
lemma join (a b t : ℝ) : decay a t * decay b t = decay (a+b) t := by
  unfold decay
  rw [← Real.exp_add]
  congr 1
  ring

-- The density of the next event while waiting is exp(-2t) per mark.
-- One mark is a low-rate arrival, the other is a switch. With work the
-- corresponding density is 2 exp(-2t) for an arrival. Discounted by
-- exp(-t), the weight for each unit of rate becomes exp(-3t).
def mark : Measure ℝ := time.withDensity (fun t => ENNReal.ofReal (decay 2 t))
theorem clocks :
    (∀ t, Real.exp (-t) * Real.exp (-t) = decay 2 t) ∧
    (∫ t, decay 2 t ∂time) = 1/2 ∧
    (∫ t, 2 * decay 2 t ∂time) = 1 ∧
    (∫ t, Real.exp (-t) * decay 2 t ∂time) = 1/3 := by
  refine ⟨?_,mass (by norm_num),?_,?_⟩
  · intro t
    simpa [decay,show (1:ℝ)+1=2 by norm_num] using join 1 1 t
  · rw [integral_mul_left, mass (by norm_num)]
    norm_num
  · have e : (fun t => Real.exp (-t) * decay 2 t) = decay 3 := by
      funext t
      simpa [decay,show (1:ℝ)+2=3 by norm_num] using join 1 2 t
    rw [e,mass (by norm_num)]

theorem nullVersions {P : ℝ → Prop} : (∀ᵐ t ∂mark, P t) ↔ ∀ᵐ t ∂time, P t := by
  have hm : Measurable (fun t => ENNReal.ofReal (decay 2 t)) :=
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)).measurable.ennreal_ofReal
  have pos (t) : ENNReal.ofReal (decay 2 t) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [mark,ae_withDensity_iff hm]
  simp only [pos,ne_eq,not_false_eq_true,true_implies]

theorem lower {f : ℝ → ℝ} {k : ℝ} (hi : Integrable (fun t => decay 3 t * f t) time)
    (h : ∀ᵐ t ∂mark, k ≤ f t) :
    k / 3 ≤ ∫ t, decay 3 t * f t ∂time := by
  have mon := integral_mono_ae ((finite (by norm_num : (0:ℝ)<3)).mul_const k) hi
    ((nullVersions.mp h).mono (fun t ht => mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le))
  rw [integral_mul_right,mass (by norm_num)] at mon
  linarith

-- Dissolve the first-event expansion of (4) at each public history.
-- A and B collect all active and suspended continuation values.
-- Prior is the continuation if no new event has yet been observed;
-- H is the *one predictable* coefficient, before either mark is known.
-- A first arrival pays prior+H including any lump. A first switch pays
-- the new active continuation plus a nonnegative lump. The nonnegative
-- remainder includes the net flow and all earlier non-event payments.
-- These constraints allow arbitrary later history dependence, including
-- contracts not paying a fixed bonus. There is no stationarity assumption.
def forward (v : ℝ) (f : ℝ → ℝ) :=
  Integrable (fun t => decay 3 t * f t) time ∧
  ∃ net : ℝ, 0 ≤ net ∧ v = net + ∫ t, decay 3 t * f t ∂time

def active (A : Set ℝ) :=
  (∀ w ∈ A, 0 ≤ w) ∧
  ∀ w ∈ A, ∃ prior H : ℝ → ℝ,
    (∀ᵐ t ∂mark, prior t ∈ A) ∧
    (∀ᵐ t ∂mark, 1 ≤ H t) ∧
    forward w (fun t => 2 * (prior t + H t))

def suspended (A B : Set ℝ) :=
  (∀ w ∈ B, 0 ≤ w) ∧
  ∀ w ∈ B, ∃ prior H restart bonus : ℝ → ℝ,
    (∀ᵐ t ∂mark, prior t ∈ B) ∧
    (∀ᵐ t ∂mark, restart t ∈ A ∧ 0 ≤ bonus t) ∧
    -- Post-state IC in a switch branch constrains the arrival gain H
    -- before drawing the mark, not the gain following the switch.
    (∀ᵐ t ∂mark, 1 ≤ H t) ∧
    forward w (fun t => prior t + H t + (restart t + bonus t))

theorem activeFloor {A : Set ℝ} (ha : active A) (v : ℝ) (hv : v ∈ A) :
    2 ≤ v := by
  have b : BddBelow A := ⟨0,ha.1⟩
  have h : 2*(sInf A+1)/3 ≤ sInf A := by
    apply le_csInf ⟨v,hv⟩
    intro w hw
    obtain ⟨prior,H,hp,hi,int,net,hn,eq⟩ := ha.2 w hw
    rw [eq]
    apply le_trans _ (le_add_of_nonneg_left hn)
    apply lower int
    filter_upwards [hp,hi] with t ht h
    linarith [csInf_le b ht]
  linarith [csInf_le b hv]

theorem initialFloor {A B : Set ℝ} (ha : active A) (hb : suspended A B)
    (v : ℝ) (hv : v ∈ B) : 3/2 ≤ v := by
  have b : BddBelow B := ⟨0,hb.1⟩
  have h : (sInf B+1+2)/3 ≤ sInf B := by
    apply le_csInf ⟨v,hv⟩
    intro w hw
    obtain ⟨prior,H,restart,bonus,hp,hr,hi,int,net,hn,eq⟩ := hb.2 w hw
    rw [eq]
    apply le_trans _ (le_add_of_nonneg_left hn)
    apply lower int
    filter_upwards [hp,hr,hi] with t ht rh h
    linarith [csInf_le b ht,activeFloor ha _ rh.1,rh.2]
  linarith [csInf_le b hv]

-- First-event semantics for an arbitrary contract with this given
-- hiring schedule. The reference IC inequality is *not* assumed here.
-- An event history records the time and its mark. Predictability identifies
-- the arrival gain at two histories that differ only in the current mark.
variable {p : GParam}
def hires (d : GInput p) (x : GPlan p) := d.after x.planned x.intensity
def prior (d : GInput p) (x : GPlan p) := d.priorPromise x.paid x.planned x.intensity
def gain (d : GInput p) (x : GPlan p) := d.arrivalGain x.paid x.planned x.intensity
def afterValue (d : GInput p) (x : GPlan p) := d.promise x.paid x.planned x.intensity

def continuation (d : GInput p) (x : GPlan p) (A B : Set ℝ) :=
  (∀ v ∈ A, 0 ≤ v) ∧ (∀ v ∈ B, 0 ≤ v) ∧
  (∀ v ∈ A, ∃ arrival : ℝ → p.Hist,
    (∀ᵐ t ∂mark, prior d x (arrival t) ∈ A ∧ hires d x (arrival t)) ∧
    forward v (fun t => 2 * (prior d x (arrival t) + gain d x (arrival t)))) ∧
  (∀ v ∈ B, ∃ arrival hire : ℝ → p.Hist,
    (∀ᵐ t ∂mark, prior d x (arrival t) ∈ B ∧ afterValue d x (hire t) ∈ A ∧
      ¬ hires d x (arrival t) ∧ hires d x (hire t) ∧
      gain d x (arrival t) = gain d x (hire t)) ∧
    forward v (fun t => prior d x (arrival t) + gain d x (arrival t) +
      (afterValue d x (hire t) + d.impulse x.paid (hire t))))

theorem force {d : GInput p} {x : GPlan p} {A B : Set ℝ}
    (mu : d.mu = 2) (base : d.baseRate = 1) (cost : d.effort = 1)
    (hx : (WholeReference.model p).feasible d x) (hc : continuation d x A B) :
    ∀ w ∈ B, 3/2 ≤ w := by
  have ic (h : p.Hist) (working : hires d x h) : 1 ≤ gain d x h := by
    have req := hx.2.2.2.2.2.2.2.2.1 h working
    norm_num [mu,base,cost,gain] at req ⊢
    exact req
  have working : active A := by
    refine ⟨hc.1,?_⟩
    intro w hw
    obtain ⟨n,hn,split⟩ := hc.2.2.1 w hw
    exact ⟨fun t => prior d x (n t),fun t => gain d x (n t),
      hn.mono (fun _ h => h.1),hn.mono (fun _ h => ic _ h.2),split⟩
  have off : suspended A B := by
    refine ⟨hc.2.1,?_⟩
    intro w hw
    obtain ⟨n,q,h,split⟩ := hc.2.2.2 w hw
    refine ⟨fun t => prior d x (n t),fun t => gain d x (n t),
      fun t => afterValue d x (q t),fun t => d.impulse x.paid (q t),?_,?_,?_,split⟩
    · exact h.mono fun _ k => k.1
    · exact h.mono fun t k => ⟨k.2.1,(hx.2.2.2.2.2.1 (q t)).2.2.1⟩
    · filter_upwards [h] with t ht
      exact (ic _ ht.2.2.2.1).trans_eq ht.2.2.2.2.symm
  exact initialFloor working off

-- Expected discounted occupation. The first switch time has density exp(-t);
-- conditionally working time T, the future work exposure is exp(-T).
def mean (f : ℝ → ℝ) := ∫ t, decay 1 t * f t ∂time
def exposure := decay 1
theorem massOne : mean (fun _ => 1) = 1 := by
  simp [mean,mass (by norm_num : (0:ℝ)<1)]
theorem affine (a b : ℝ) :
    mean (fun t => a + b*exposure t) = a + b/2 := by
  have h (t) : decay 1 t * (a + b * exposure t) = a * decay 1 t + b * decay 2 t := by
    unfold exposure
    rw [show decay 2 t = decay 1 t * decay 1 t by
      simpa [show (1:ℝ)+1=2 by norm_num] using (join 1 1 t).symm]
    ring
  unfold mean
  simp only [h]
  rw [integral_add ((finite (by norm_num : (0:ℝ)<1)).const_mul _)
    ((finite (by norm_num : (0:ℝ)<2)).const_mul _),integral_mul_left,integral_mul_left,
    mass (by norm_num),mass (by norm_num)]
  ring
theorem occupancy : mean exposure = 1/2 ∧ mean (fun t => 1-exposure t) = 1/2 := by
  constructor
  · simpa using affine 0 1
  · simp only [show (fun t => 1-exposure t) = (fun t => 1+(-1)*exposure t) by
      funext; ring, affine]
    norm_num

-- For deviations, no claim of constant effort, independence of effort
-- from history, or determinism is required. On an active interval the
-- intensity is 1+e with effort cost e. This is the compensator identity
-- for the single predictable mark exp(-t) * 1{T<t}, where T is the hire.
def costPV (T : ℝ) (e : ℝ → ℝ) := ∫ t in Ioi T, Real.exp (-t) * e t
def arrivalsPV (T : ℝ) (e : ℝ → ℝ) := ∫ t in Ioi T, Real.exp (-t) * (1+e t)
theorem pathCost (T : ℝ) (e : ℝ → ℝ) (h : IntegrableOn (fun t => Real.exp (-t)*e t) (Ioi T)) :
    arrivalsPV T e = exposure T + costPV T e := by
  have ie : IntegrableOn (fun t => Real.exp (-t)) (Ioi T) := by
    by_contra no
    have he := integral_exp_neg_Ioi T
    rw [integral_undef no] at he
    exact (Real.exp_pos _).ne he
  simp only [arrivalsPV, costPV, mul_add, mul_one]
  rw [integral_add ie h, integral_exp_neg_Ioi]
  simp [exposure,decay]

theorem globalIC {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℝ) (e : Ω → ℝ → ℝ) (bonus : Ω → ℝ)
    (exponential : ∀ f : ℝ → ℝ, Measurable f → (∀ t ∈ Ioi (0:ℝ), |f t| ≤ 1) →
      (∫ w, f (T w) ∂μ) = mean f)
    (hasTime : ∀ᵐ w ∂μ, IntegrableOn (fun t => Real.exp (-t)*e w t) (Ioi (T w)))
    (iT : Integrable (fun w => exposure (T w)) μ)
    (iB : Integrable bonus μ)
    (iE : Integrable (fun w => costPV (T w) (e w)) μ)
    (compensator : (∫ w, bonus w ∂μ) = ∫ w, arrivalsPV (T w) (e w) ∂μ) :
    (∫ w, exposure (T w) + bonus w - costPV (T w) (e w) ∂μ) = 1 := by
  have e0 : (∫ w, exposure (T w) ∂μ) = 1/2 := by
    refine (exponential exposure ?_ ?_).trans occupancy.1
    · exact (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)).measurable
    · intro t ht
      simp only [exposure,decay,one_mul,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt ht))
  have id' : (∫ w, arrivalsPV (T w) (e w) ∂μ) =
      ∫ w, exposure (T w) + costPV (T w) (e w) ∂μ :=
    integral_congr_ae (hasTime.mono fun w hw => pathCost _ _ hw)
  have itb : Integrable (fun w => exposure (T w) + bonus w) μ := iT.add iB
  rw [integral_sub itb iE,integral_add iT iB,compensator,id',
      integral_add iT iE,e0]
  ring

-- Evaluate the actual submitted fields on the test contract alone.
-- Rewards from the waiting period are never paid to the agent. We first
-- integrate out arrivals conditional on the exponential hiring time T.
-- A histogram suffices for the finite-history integrals: each time
-- integrand is constant on each phase, pre-hire arrivals have gain 0.
inductive Mode where
  | idle | starts | running
  deriving DecidableEq
structure Hist where
  mode : Mode
  waiting : ℝ
  working : ℝ
  idleCount : ℕ
  count : ℕ
  jump : Bool
  idleNonneg : 0 ≤ waiting
  activeNonneg : 0 ≤ working

def zero : Hist := ⟨.idle,0,0,0,0,false,le_rfl,le_rfl⟩
def pre (h : Hist) : Prop := h.mode = .running
def post (h : Hist) : Prop := h.mode ≠ .idle
def wage (h : Hist) : ℝ := if post h then 1 else 0
def extra (h : Hist) : ℝ := if pre h then 1 else 0
def hazard (h : Hist) : ℝ := if pre h then 0 else 1
def paid (h : Hist) : ℝ := h.working + h.count
def impulse (h : Hist) : ℝ := if h.jump then extra h else 0
def preValue (h : Hist) : ℝ := if pre h then 2 else 1
def postValue (h : Hist) : ℝ := if post h then 2 else 1
def loss (h : Hist) : ℝ := if pre h then 0 else -1
def starting : Hist := ⟨.starts,1,0,0,0,false,zero_le_one,le_rfl⟩
def running : Hist := ⟨.running,1,1,0,0,false,zero_le_one,zero_le_one⟩
def par : GParam := ⟨Hist, ℝ⟩
def offer : GPlan par := ⟨paid,fun _ => 0,hazard⟩

-- This restriction describes only the values looked up for this offer.
-- It does not define admissibility or estimate gains for other contracts.
def slice : GInput par where
  mu := 2
  baseRate := 1
  revenue := 6
  effort := 1
  operating := 1
  setup := 1
  rate := 1
  rho := 1
  cap := 100
  predictable := fun f => ∀ h k, (pre h ↔ pre k) → f h = f k
  integrableRate := fun f => ∀ h, 0 ≤ f h ∧ f h ≤ 1
  counting := fun f => ∀ h k, h.waiting ≤ k.waiting → h.working ≤ k.working → h.count ≤ k.count → f h ≤ f k
  paymentProcess := fun f => ∀ h k, h.waiting ≤ k.waiting → h.working ≤ k.working → h.count ≤ k.count → f h ≤ f k
  flow := fun _ => wage
  impulse := fun _ => impulse
  initial := fun _ => zero
  before := fun _ _ => pre
  after := fun _ _ => post
  switches := fun _ _ h => if post h then 1 else 0
  priorPromise := fun _ _ _ => preValue
  promise := fun _ _ _ => postValue
  arrivalGain := fun _ _ _ => extra
  switchLoss := fun _ _ _ => loss
  timeIntegral := fun f h => h.waiting * f zero + h.working * f running
  arrivalIntegral := fun f h => h.idleCount * f zero + h.count * f running
  switchIntegral := fun f h => if post h then f starting else 0
  discountedCount := fun _ T => 1 + exposure T
  discountedPayments := fun _ _ T => exposure T + 2*exposure T
  discountedTime := fun _ f T => (1-exposure T) * f zero + exposure T * f running
  discountedChanges := fun _ f T => exposure T * f starting
  expect := fun _ _ => mean

theorem admitted : (WholeReference.model par).accepts slice := by
  norm_num [WholeReference.model,slice]

theorem relevant : (submitted par).feasible slice offer := by
  simp only [submitted,slice,offer]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro h k _ h1 h2
    exact add_le_add h1 (Nat.cast_le.mpr h2)
  · intros; exact le_rfl
  · intro h k hk; simp only [hazard,hk]
  · intro h; unfold hazard; split <;> norm_num
  · intro h; unfold hazard; split <;> norm_num
  · intro h
    by_cases e : post h
    · exact ⟨Nat.zero_le _,fun _ => ⟨0,by simp [e]⟩,fun _ => e⟩
    · simp only [if_neg e]
      exact ⟨Nat.zero_le _,fun h' => (e h').elim,by rintro ⟨k,hk⟩; exact hk.elim⟩
  · intro h
    refine ⟨?_,?_,add_nonneg h.activeNonneg (Nat.cast_nonneg _)⟩
    · unfold impulse extra; split_ifs <;> norm_num
    · simp only [wage,one_mul]
      exact le_rfl
  · simp [impulse,zero,post,running,postValue,massOne]
    change mean (fun _ => 1) = mean (fun t => 2*exposure t)
    rw [massOne]
    simpa using (affine 0 2).symm
  · intro h k hk; simp only [extra,hk]
  · intro h k hk; simp only [loss,hk]
  · intro h
    refine ⟨(0:ℝ),?_⟩
    rcases h with ⟨s,i,a,_,n,j,hi,ha⟩
    cases s <;> simp [preValue,postValue,loss,extra,hazard,wage,zero,pre,post,
      starting,running,paid] <;> ring
  · intro h
    simp [impulse,zero,postValue,post,massOne]
    change (_ ∧ (0 ≤ mean (fun _ => 1) ∧ mean (fun _ => 1) ≤ 100))
    rw [massOne]
    split <;> norm_num
  · intro h _
    unfold preValue extra loss
    split_ifs <;> norm_num
  · intro h he
    norm_num [extra,he]

theorem earned : (submitted par).value slice offer = 7 := by
  simp [submitted,slice,offer,zero,pre,post,starting]
  have e : (fun t => 6*(1+exposure t) - (exposure t + 2*exposure t) - exposure t) =
     (fun t => 6 + 2 * exposure t) := by funext; ring
  change mean (fun t => 6*(1+exposure t) - (exposure t + 2*exposure t) - exposure t) = 7
  rw [e,affine]
  norm_num


theorem forwardConst (r : ℝ) : forward (r/3) (fun _ => r) := by
  refine ⟨(finite (by norm_num : (0:ℝ)<3)).mul_const r,0,le_rfl,?_⟩
  rw [integral_mul_right, mass (by norm_num)]
  ring

def hit (t : ℝ) : Hist := ⟨.idle,max 0 t,0,1,0,true,le_max_left _ _,le_rfl⟩
def openAt (t : ℝ) : Hist := ⟨.starts,max 0 t,0,0,0,false,le_max_left _ _,le_rfl⟩
def workHit (t : ℝ) : Hist := ⟨.running,1,max 0 t,0,1,true,zero_le_one,le_max_left _ _⟩

-- Derive the promised utilities by the first-event recursion. In work
-- the wage cancels effort, so only the next arrival and the future
-- continuation remain. While suspended, a switch starts this same job.
theorem promises : continuation slice offer {2} {1} := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv; rw [Set.mem_singleton_iff.mp hv]; norm_num
  · intro v hv; rw [Set.mem_singleton_iff.mp hv]; norm_num
  · intro v hv
    rw [Set.mem_singleton_iff.mp hv]
    refine ⟨workHit,Filter.eventually_of_forall ?_,?_⟩
    · intro t
      simp [prior,hires,slice,workHit,preValue,pre,post]
    · simp [prior,gain,slice,workHit,preValue,pre,extra]
      convert forwardConst (2*(2+1)) using 1
      norm_num
  · intro v hv
    rw [Set.mem_singleton_iff.mp hv]
    refine ⟨hit,openAt,Filter.eventually_of_forall ?_,?_⟩
    · intro t
      simp [prior,afterValue,gain,hires,slice,offer,hit,openAt,preValue,postValue,pre,post,extra]
    · simp [prior,afterValue,gain,hires,slice,offer,hit,openAt,preValue,postValue,pre,post,extra,impulse]
      convert forwardConst (1+2) using 1
      norm_num

theorem outlay : mean (fun t => exposure t + 2*exposure t) = 3/2 := by
  have g : (fun t => exposure t + 2*exposure t) = (fun t => 0 + 3*exposure t) := by
    funext; ring
  rw [g,affine]
  norm_num

-- This conclusion does not use the distinction between cumulative
-- switch counts and switch increments. force uses only the reference
-- incentive inequality and nonnegative lump payments.
theorem rejected : ¬ (WholeReference.model par).feasible slice offer := by
  intro hx
  have h := force (d := slice) (x := offer) rfl rfl rfl hx promises 1 (by simp)
  norm_num at h

theorem witness :
    (WholeReference.model par).accepts slice ∧
    PlanGraph.Reachable (submitted par) slice offer 7 ∧
    ∀ v, ¬ PlanGraph.Reachable (WholeReference.model par) slice offer v := by
  refine ⟨admitted,⟨offer,relevant,rfl,earned⟩,?_⟩
  rintro v ⟨x,hx,hobs,_⟩
  change x = offer at hobs
  exact rejected (hobs ▸ hx)


-- This bound quantifies over all predictable versions of H and all
-- payment rules for the same operating schedule. The initial equation
-- is (2),(4): expected wages less effort = initial lump + W₀. The two
-- moments come from the intensities 1/2 phases (rates 1 and 2), and
-- the single setup at T. They do not specify the objective or a bound
-- on payments. No maximization over different schedules is inferred.
def fees (d : GInput p) (x : GPlan p) :=
  d.discountedChanges d.rate (fun h => if ¬ d.before x.planned x.intensity h ∧
    d.after x.planned x.intensity h then d.setup else 0)

theorem strictGap {d : GInput p} {x : GPlan p} {A B : Set ℝ}
    [MeasurableSpace p.Omega] (μ : Measure p.Omega) [IsProbabilityMeasure μ]
    (mu : d.mu = 2) (base : d.baseRate = 1) (cost : d.effort = 1)
    (oper : d.operating = 1) (rev : d.revenue = 6) (setup : d.setup = 1)
    (r : d.rate = 1) (rho : d.rho = 1)
    (hx : (WholeReference.model p).feasible d x)
    (hc : continuation d x A B)
    (law : ∀ f, d.expect x.planned x.intensity f = ∫ w, f w ∂μ)
    (ic : Integrable (d.discountedCount d.rate) μ)
    (ip : Integrable (d.discountedPayments d.rate x.paid) μ)
    (if' : Integrable (fees d x) μ)
    (count : (∫ w, d.discountedCount d.rate w ∂μ) = 1 + mean exposure)
    (changeCost : (∫ w, fees d x w ∂μ) = mean exposure)
    (start : ∃ v ∈ B, ∃ lump : ℝ, 0 ≤ lump ∧
      v + lump = (∫ w, d.discountedPayments d.rho x.paid w ∂μ) - mean exposure) :
    2 ≤ (∫ w, d.discountedPayments d.rate x.paid w ∂μ) ∧
    (WholeReference.model p).value d x ≤ 13/2 ∧
    (WholeReference.model p).value d x < (submitted par).value slice offer := by
  obtain ⟨v,hv,g,hg,eq⟩ := start
  rw [show d.rho = d.rate from rho.trans r.symm] at eq
  have low := force mu base cost hx hc v hv
  have payments : 2 ≤ (∫ w, d.discountedPayments d.rate x.paid w ∂μ) := by
    linarith [occupancy.1]
  have bound : (WholeReference.model p).value d x ≤ 13/2 := by
    simp only [WholeReference.model,oper,cost,rev,sub_self,zero_mul,sub_zero,law]
    change (∫ w, 6 * d.discountedCount d.rate w -
      d.discountedPayments d.rate x.paid w - fees d x w ∂μ) ≤ 13/2
    have hi : Integrable (fun w => 6*d.discountedCount d.rate w -
        d.discountedPayments d.rate x.paid w) μ := (ic.const_mul _).sub ip
    rw [integral_sub hi if',integral_sub (ic.const_mul _) ip,integral_mul_left,
      count,changeCost,occupancy.1]
    linarith
  exact ⟨payments,bound,bound.trans_lt (by rw [earned]; norm_num)⟩

#print axioms Hire41.witness
#print axioms Hire41.strictGap
#print axioms Hire41.globalIC


-- A second derivation retaining every arrival time (not only the
-- first-moment projection). Time is reset after any given public history.
-- If employment has started, the residual waiting time T is zero.
structure Trajectory where
  T : ℝ
  t : ℕ → ℝ
  start : 0 ≤ T
  positive : ∀ n, 0 < t n
  strict : StrictMono t
  noCommon : ∀ n, t n ≠ T
  finitePast : ∀ u, Set.Finite {n | t n ≤ u}
  finitePV : Summable (fun n => Real.exp (-(t n)))

def workPV (w : Trajectory) : ℝ := exposure w.T
def beforePV (w : Trajectory) := ∑' n, if w.t n < w.T then Real.exp (-w.t n) else 0
def bonusPV (w : Trajectory) := ∑' n, if w.T < w.t n then Real.exp (-w.t n) else 0
def totalPV (w : Trajectory) := ∑' n, Real.exp (-w.t n)

theorem splitPV (w : Trajectory) : totalPV w = beforePV w + bonusPV w := by
  have s (P : ℕ → Prop) [DecidablePred P] :
      Summable (fun n => if P n then Real.exp (-w.t n) else 0) := by
    apply Summable.of_nonneg_of_le _ _ w.finitePV
    · intro n
      split <;> simp [Real.exp_pos, (Real.exp_pos _).le]
    · intro n
      split <;> simp [Real.exp_pos, (Real.exp_pos _).le]
  unfold totalPV beforePV bonusPV
  rw [← tsum_add (s _) (s _)]
  apply tsum_congr
  intro n
  rcases lt_or_gt_of_ne (w.noCommon n) with h|h
  · simp [h,not_lt_of_ge h.le]
  · simp [h,not_lt_of_ge h.le]

-- Public state derived from the full path, including each arrival time.
def onPath (w : Trajectory) (u : ℝ) (hu : 0 ≤ u) : Hist :=
  { mode := if u < w.T then .idle else if u = w.T then .starts else .running
    waiting := min u w.T
    working := max 0 (u-w.T)
    idleCount := ((w.finitePast u).toFinset.filter (fun n => w.t n < w.T)).card
    count := ((w.finitePast u).toFinset.filter (fun n => w.T < w.t n)).card
    jump := decide (∃ n, w.t n = u)
    idleNonneg := le_min hu w.start
    activeNonneg := le_max_left _ _ }

theorem observed (w : Trajectory) (u : ℝ) (hu : 0 ≤ u) :
    (pre (onPath w u hu) ↔ w.T < u) ∧
    (post (onPath w u hu) ↔ w.T ≤ u) ∧
    (paid (onPath w u hu) = max 0 (u - w.T) +
      ∑ n ∈ (w.finitePast u).toFinset, if w.T < w.t n then (1:ℝ) else 0) := by
  have h : paid (onPath w u hu) = max 0 (u - w.T) +
      ∑ n ∈ (w.finitePast u).toFinset, if w.T < w.t n then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [paid,onPath]
  refine ⟨?_,?_,h⟩
  · rcases lt_trichotomy u w.T with lt|eq|gt
    · simp [pre,onPath,lt,not_lt_of_ge lt.le]
    · simp [pre,onPath,eq]
    · simp [pre,onPath,gt,not_lt_of_ge gt.le,gt.ne']
  · rcases lt_trichotomy u w.T with lt|eq|gt
    · simp [post,onPath,lt,not_le_of_gt lt]
    · simp [post,onPath,eq]
    · simp [post,onPath,gt,gt.le,not_lt_of_ge gt.le,gt.ne']

variable [MeasurableSpace Trajectory]

-- These are exactly the compensator evaluations for discounted dN before
-- and after activation. They are not assumptions on the agent's utility.
def effortLaw (μ : Measure Trajectory) (e : Trajectory → ℝ → ℝ) :=
  (∀ᵐ w ∂μ, IntegrableOn (fun t => Real.exp (-t)*e w t) (Ioi w.T)) ∧
  Integrable workPV μ ∧ Integrable bonusPV μ ∧
  Integrable (fun w => costPV w.T (e w)) μ ∧
  (∫ w, bonusPV w ∂μ) = ∫ w, arrivalsPV w.T (e w) ∂μ

def waitingLaw (μ : Measure Trajectory) :=
  ∀ f : ℝ → ℝ, Measurable f → (∀ t ∈ Ioi (0:ℝ), |f t| ≤ 1) →
    (∫ w, f w.T ∂μ) = mean f

def netPay (e : Trajectory → ℝ → ℝ) (w : Trajectory) :=
  workPV w + bonusPV w - costPV w.T (e w)

theorem residual (μ : Measure Trajectory) [IsProbabilityMeasure μ]
    (e : Trajectory → ℝ → ℝ) (law : effortLaw μ e) :
    (waitingLaw μ → (∫ w, netPay e w ∂μ) = 1) ∧
    ((∀ᵐ w ∂μ, w.T = 0) → (∫ w, netPay e w ∂μ) = 2) := by
  obtain ⟨h,iT,iB,iE,comp⟩ := law
  refine ⟨fun tw => globalIC μ Trajectory.T e bonusPV tw h iT iB iE comp,?_⟩
  intro started
  have id' : (∫ w, arrivalsPV w.T (e w) ∂μ) =
      ∫ w, workPV w + costPV w.T (e w) ∂μ :=
    integral_congr_ae (h.mono fun w hw => pathCost _ _ hw)
  have value : (∫ w, workPV w ∂μ) = 1 := by
    have eq : (∫ w, workPV w ∂μ) = ∫ (_ : Trajectory), (1:ℝ) ∂μ :=
      integral_congr_ae (started.mono fun w hw => by simp [workPV,exposure,decay,hw])
    simpa using eq
  have itb : Integrable (fun w => workPV w + bonusPV w) μ := iT.add iB
  simp only [netPay]
  rw [integral_sub itb iE,integral_add iT iB,comp,id',integral_add iT iE,value]
  ring


-- An explicit check against substitution of alternative *versions* of
-- the predictable arrival gain. Both possible first marks have the same
-- density. The exact-same waiting contract restores W=1 after the first
-- arrival and pays nothing there. This proof even allows null exceptions.
theorem noVersion (Hn Hq : ℝ → ℝ)
    (predictable : ∀ᵐ t ∂mark, Hn t = Hq t)
    (arrival : ∀ᵐ t ∂mark, Hn t = postValue (hit t) + impulse (hit t) - preValue (hit t))
    (postIC : ∀ᵐ t ∂mark, post (openAt t) → 1 ≤ Hq t) : False := by
  have low : ∀ᵐ t ∂mark, 1 ≤ (0:ℝ) := by
    filter_upwards [predictable,arrival,postIC] with t hp ha hi
    specialize hi (by simp [post,openAt])
    rw [← hp,ha] at hi
    simpa [postValue,preValue,hit,pre,post,impulse,extra] using hi
  have l := lower (f := fun _ => 0) (k := 1) (by simp) low
  norm_num at l

def full : Trajectory → ℝ → ℝ := fun _ _ => 1
theorem fullCost (w : Trajectory) : costPV w.T (full w) = workPV w := by
  simp [costPV,full,integral_exp_neg_Ioi,workPV,exposure,decay]

-- Choose the waiting exponential clock. No switch is initiated by D.
-- Before activation the arrival intensity is 1, under full effort 2.
def compliance (μ : Measure Trajectory) :=
  waitingLaw μ ∧ effortLaw μ full ∧
  Integrable beforePV μ ∧
  (∫ w, beforePV w ∂μ) = ∫ w, (1-workPV w) ∂μ

variable {μ : Measure Trajectory} [IsProbabilityMeasure μ]

theorem moment (hw : waitingLaw μ) : (∫ w, workPV w ∂μ) = 1/2 := by
  refine (hw exposure ?_ ?_).trans occupancy.1
  · exact (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)).measurable
  · intro t ht
    simp only [exposure,decay,one_mul,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt ht))

theorem submittedPay (law : compliance μ) :
    (∫ w, bonusPV w ∂μ) = 1 ∧
    (∫ w, (workPV w + bonusPV w) ∂μ) = 3/2 ∧
    (∫ w, totalPV w ∂μ) = 3/2 := by
  have a := (residual μ full law.2.1).1 law.1
  simp [netPay,fullCost] at a
  have b := moment law.1
  have f := law.2.2.2
  rw [integral_sub (integrable_const (1:ℝ)) law.2.1.2.1,b] at f
  simp at f
  refine ⟨a,?_,?_⟩
  · rw [integral_add law.2.1.2.1 law.2.1.2.2.1,b,a]; norm_num
  · simp only [splitPV]
    rw [integral_add law.2.2.1 law.2.1.2.2.1,a,f]; norm_num

def fullP : GParam := ⟨Hist,Trajectory⟩
def fullOffer : GPlan fullP := ⟨paid,fun _ => 0,hazard⟩
def pathData (μ : Measure Trajectory) : GInput fullP where
  mu := 2
  baseRate := 1
  revenue := 6
  effort := 1
  operating := 1
  setup := 1
  rate := 1
  rho := 1
  cap := 100
  predictable := fun f => ∀ h k, (pre h ↔ pre k) → f h = f k
  integrableRate := fun f => ∀ h, 0 ≤ f h ∧ f h ≤ 1
  counting := fun f => ∀ h k, h.waiting ≤ k.waiting → h.working ≤ k.working → h.count ≤ k.count → f h ≤ f k
  paymentProcess := fun f => ∀ h k, h.waiting ≤ k.waiting → h.working ≤ k.working → h.count ≤ k.count → f h ≤ f k
  flow := fun _ => wage
  impulse := fun _ => impulse
  initial := fun _ => zero
  before := fun _ _ => pre
  after := fun _ _ => post
  switches := fun _ _ h => if post h then 1 else 0
  priorPromise := fun _ _ _ => preValue
  promise := fun _ _ _ => postValue
  arrivalGain := fun _ _ _ => extra
  switchLoss := fun _ _ _ => loss
  timeIntegral := fun f h => h.waiting * f zero + h.working * f running
  arrivalIntegral := fun f h => h.idleCount * f zero + h.count * f running
  switchIntegral := fun f h => if post h then f starting else 0

  discountedCount := fun _ => totalPV
  discountedPayments := fun _ _ w => workPV w + bonusPV w
  discountedTime := fun _ f w => (1-workPV w) * f zero + workPV w * f running
  discountedChanges := fun _ f w => workPV w * f starting
  expect := fun _ _ f => ∫ w, f w ∂μ

theorem pathAdmit (law : compliance μ) :
    (submitted fullP).feasible (pathData μ) fullOffer := by
  simp only [submitted,pathData,fullOffer]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro h k _ h1 h2
    exact add_le_add h1 (Nat.cast_le.mpr h2)
  · intros; exact le_rfl
  · intro h k hk; simp only [hazard,hk]
  · intro h; unfold hazard; split <;> norm_num
  · intro h; unfold hazard; split <;> norm_num
  · intro h
    by_cases e : post h
    · exact ⟨Nat.zero_le _,fun _ => ⟨0,by simp [e]⟩,fun _ => e⟩
    · simp only [if_neg e]
      exact ⟨Nat.zero_le _,fun h' => (e h').elim,by rintro ⟨k,hk⟩; exact hk.elim⟩
  · intro h
    refine ⟨?_,?_,add_nonneg h.activeNonneg (Nat.cast_nonneg _)⟩
    · unfold impulse extra; split_ifs <;> norm_num
    · simp only [wage,one_mul]
      exact le_rfl
  · simp [impulse,zero,post,running,postValue]
    exact (submittedPay law).1.symm
  · intro h k hk; simp only [extra,hk]
  · intro h k hk; simp only [loss,hk]
  · intro h
    obtain ⟨w,_⟩ := nonempty_of_measure_ne_zero (show μ univ ≠ 0 by simp)
    refine ⟨w,?_⟩
    rcases h with ⟨s,i,a,_,n,j,hi,ha⟩
    cases s <;> simp [preValue,postValue,loss,extra,hazard,wage,zero,pre,post,
      starting,running,paid] <;> ring
  · intro h
    simp [impulse,zero,postValue,post]
    split <;> norm_num
  · intro h _
    unfold preValue extra loss
    split_ifs <;> norm_num
  · intro h he
    norm_num [extra,he]

theorem pathValue (law : compliance μ) :
    (submitted fullP).value (pathData μ) fullOffer = 7 := by
  simp [submitted,pathData,fullOffer,zero,pre,post,starting]
  change (∫ w, 6 * totalPV w - (workPV w + bonusPV w) - workPV w ∂μ) = 7
  have iC : Integrable totalPV μ := by
    simp only [show totalPV = fun w => beforePV w + bonusPV w by funext w; exact splitPV w]
    exact law.2.2.1.add law.2.1.2.2.1
  have iP : Integrable (fun w => workPV w + bonusPV w) μ :=
    law.2.1.2.1.add law.2.1.2.2.1
  have iR : Integrable (fun w => 6*totalPV w - (workPV w + bonusPV w)) μ :=
    (iC.const_mul _).sub iP
  rw [integral_sub iR law.2.1.2.1,integral_sub (iC.const_mul _) iP,
    integral_mul_left,(submittedPay law).2.2,(submittedPay law).2.1,moment law.1]
  norm_num

#print axioms Hire41.noVersion
#print axioms Hire41.residual
#print axioms Hire41.pathAdmit
#print axioms Hire41.pathValue


-- Every deviation and compliance can live on a different law. The
-- observable contract includes the full payment process, D and q.
theorem pathWitness (law : compliance μ) :
    (WholeReference.model fullP).accepts (pathData μ) ∧
    PlanGraph.Reachable (submitted fullP) (pathData μ) fullOffer 7 ∧
    (∀ ν : Measure Trajectory, IsProbabilityMeasure ν →
      ∀ e, waitingLaw ν → effortLaw ν e →
      (∫ w, netPay e w ∂ν) ≤ (∫ w, netPay full w ∂μ)) ∧
    ∀ v, ¬ PlanGraph.Reachable (WholeReference.model fullP) (pathData μ) fullOffer v := by
  refine ⟨?_,⟨_,pathAdmit law,rfl,pathValue law⟩,?_,?_⟩
  · norm_num [WholeReference.model,pathData]
  · intro ν hn e h e'
    rw [(residual ν e e').1 h,(residual μ full law.2.1).1 law.1]
  · rintro v ⟨x,hx,hobs,_⟩
    change x = fullOffer at hobs
    subst x
    apply noVersion (fun t => gain (pathData μ) fullOffer (hit t))
      (fun t => gain (pathData μ) fullOffer (openAt t))
    · apply Filter.eventually_of_forall
      intro t
      simp [gain,pathData,extra,hit,openAt,pre]
    · apply Filter.eventually_of_forall
      intro t
      simp [gain,pathData,extra,postValue,preValue,hit,pre,post,impulse]
    · apply Filter.eventually_of_forall
      intro t h
      have ic := hx.2.2.2.2.2.2.2.2.1 (openAt t) h
      norm_num [gain,pathData] at ic ⊢
      exact ic
#print axioms Hire41.observed
#print axioms Hire41.splitPV
#print axioms Hire41.clocks
#print axioms Hire41.pathWitness

end
end Hire41
