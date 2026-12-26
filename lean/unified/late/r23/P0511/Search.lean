import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace Search511
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- data, paths, actions. true = up, false = down. The public history
-- determines the machine state by the parity of the realized jump count.
variable {Ω : Type} [MeasurableSpace Ω]
abbrev Act (Ω : Type) := Ω → ℝ → Bool
structure Machine (Ω : Type) where
  r : ℝ
  R : ℝ
  μ : Bool → Bool → ℝ
  cost : Bool → ℝ
  N : Ω → ℝ → ℕ
  marked : Ω → Set ℝ
  disc : 0 < r
  revenue : 0 < R
  origin : ∀ w, N w 0 = 0
  jump : ∀ w t, t ∈ marked w → 0 < t
  rates : 0 < μ true true ∧ μ true true < μ true false ∧
          0 < μ false false ∧ μ false false < μ false true
  nonneg : ∀ i, 0 ≤ cost i
def state (d : Machine Ω) (i : Bool) (w : Ω) (t : ℝ) :=
  if d.N w t % 2 = 0 then i else !i
def outside (d : Machine Ω) (i : Bool) :=
  d.R/d.r * ((if i then d.r else 0)+d.μ false false) /
    (d.r+d.μ true false+d.μ false false)

-- controls, payments, stop. none represents infinity, M includes payment atoms.
structure Contract (Ω : Type) where
  D : Ω → Option ℝ
  q : Ω → ℝ → ℝ
  M : Ω → Measure ℝ
def ledger (c : Contract Ω) (w : Ω) (t : ℝ) := c.M w (Ico 0 t)
def instant (c : Contract Ω) (w : Ω) (t : ℝ) := c.M w {t}
def stop (d : Machine Ω) (c : Contract Ω) (w : Ω) : Option ℝ :=
  let ends := {s | c.D w = some s ∨ s ∈ d.marked w}
  if ends.Nonempty then some (sInf ends) else none
def active (u : Option ℝ) : Set ℝ :=
  match u with
  | none => Ici 0
  | some t => Icc 0 t
def paid (d : Machine Ω) (c : Contract Ω) (w : Ω) :=
  ∫ t in active (stop d c w), Real.exp (-d.r*t) ∂c.M w
def kept (d : Machine Ω) (i : Bool) (c : Contract Ω) (a : Act Ω) (w : Ω) :=
  ∫ t in active (stop d c w), Real.exp (-d.r*t) *
    (if a w t then 0 else d.cost (state d i w t))
def net (d : Machine Ω) (i : Bool) (c : Contract Ω) (w : Ω) :=
  ∫ t in active (stop d c w), Real.exp (-d.r*t) *
    ((if state d i w t then d.R else 0) - d.cost (state d i w t))
def terminal (d : Machine Ω) (i : Bool) (c : Contract Ω) (w : Ω) :=
  match stop d c w with
  | none => 0
  | some t => Real.exp (-d.r*t) * outside d (state d i w t)
abbrev Laws (Ω : Type) [MeasurableSpace Ω] :=
  Bool → Act Ω → Contract Ω → Measure Ω
def agent (d : Machine Ω) (P : Laws Ω) (i : Bool) (c : Contract Ω) (a : Act Ω) :=
  ∫ w, paid d c w + kept d i c a w ∂P i a c
def profit (d : Machine Ω) (P : Laws Ω) (i : Bool) (c : Contract Ω) (a : Act Ω) :=
  ∫ w, net d i c w - paid d c w + terminal d i c w ∂P i a c

-- An immediate deterministic termination requires neither a jump nor a
-- decision about how a hypothetical mark before time zero would be drawn.
def now (Ω : Type) : Contract Ω := ⟨fun _ => some 0,fun _ _ => 1,fun _ => 0⟩
def full : Act Ω := fun _ _ => true

theorem stopsNow (d : Machine Ω) (w : Ω) : stop d (now Ω) w = some 0 := by
  let E : Set ℝ := {s | (now Ω).D w = some s ∨ s ∈ d.marked w}
  have he : IsLeast E 0 := by
    constructor
    · exact Or.inl rfl
    · intro s hs
      rcases hs with hs|hs
      · have ht : (0:ℝ) = s := Option.some.inj hs
        exact ht.le
      · exact (d.jump w s hs).le
  change (if E.Nonempty then some (sInf E) else none) = some 0
  rw [if_pos (show E.Nonempty from ⟨0,he.1⟩), he.csInf_eq]

theorem immediate (d : Machine Ω) (P : Laws Ω) (i : Bool) (a : Act Ω) :
    agent d P i (now Ω) a = 0 := by
  simp only [agent,paid,kept,stopsNow,active]
  simp [now]

theorem globalIC (d : Machine Ω) (P : Laws Ω) :
    ∀ i a, agent d P i (now Ω) a ≤ agent d P i (now Ω) full := by
  intro i a
  rw [immediate,immediate]

theorem settlement (d : Machine Ω) (P : Laws Ω) (i : Bool) (a : Act Ω)
    (hp : IsProbabilityMeasure (P i a (now Ω))) :
    profit d P i (now Ω) a = outside d i := by
  letI := hp
  have hs : ∀ w, net d i (now Ω) w - paid d (now Ω) w +
      terminal d i (now Ω) w = outside d i := by
    intro w
    simp only [net,paid,terminal,stopsNow,active]
    simp [state,d.origin,now]
  simp [profit,hs]

-- mark, threshold, localIC. Under q=1 and W₀₋=0, the average mark
-- is zero for every H. This includes either convention for θ₀₋.
def gain (q W H : ℝ) := (1-q)*H-q*W
def localIC (d : Machine Ω) (up : Bool) (q W H : ℝ) :=
  if up then d.cost true/(d.μ true false-d.μ true true) ≤ -gain q W H
  else d.cost false/(d.μ false true-d.μ false false) ≤ gain q W H
theorem noLocalAtZero (d : Machine Ω) (P : Laws Ω)
    (hc : ∀ i, 0 < d.cost i) (i before : Bool) (H : ℝ) :
    ¬ localIC d before 1 (agent d P i (now Ω) full) H := by
  have u := div_pos (hc true) (sub_pos.mpr d.rates.2.1)
  have v := div_pos (hc false) (sub_pos.mpr d.rates.2.2.2)
  cases before <;> simp [localIC,gain,immediate] <;> linarith
#print axioms stopsNow
#print axioms globalIC
#print axioms settlement
#print axioms noLocalAtZero
end Search511
end

noncomputable section
namespace Search511
open MeasureTheory Set Filter
variable {Ω : Type} [MeasurableSpace Ω]
-- An actual parameter tuple. Any machine realization with these intensities and
-- any compatible marking laws are allowed. The initial state and its pre-state are up.
def sample (d : Machine Ω) := d.r = 1 ∧ d.R = 1 ∧
  d.μ true true = 1 ∧ d.μ true false = 2 ∧ d.μ false false = 1 ∧
  d.μ false true = 2 ∧ d.cost true = 1 ∧ d.cost false = 1
def instantiate (d : Machine Ω) : Machine Ω where
  r := 1
  R := 1
  μ := fun i a => if i = a then 1 else 2
  cost := fun _ => 1
  N := d.N
  marked := d.marked
  disc := zero_lt_one
  revenue := zero_lt_one
  origin := d.origin
  jump := d.jump
  rates := by norm_num
  nonneg := fun _ => zero_le_one

theorem actualRates (d : Machine Ω) : sample (instantiate d) := by
  simp [sample,instantiate]

def betaUp (d : Machine Ω) := d.cost true / (d.μ true false-d.μ true true)
def betaDown (d : Machine Ω) := d.cost false / (d.μ false true-d.μ false false)
def localStart (d : Machine Ω) (P : Laws Ω) (c : Contract Ω) :=
  let W := agent d P true c full
  ∃ q H : ℝ, q ∈ Icc 0 1 ∧ 0 ≤ W ∧ 0 ≤ W+H ∧ localIC d true q W H

theorem entryPrice (d : Machine Ω) (P : Laws Ω) (c : Contract Ω)
    (hl : localStart d P c) : betaUp d ≤ agent d P true c full := by
  obtain ⟨q,H,hq,_,hn,hi⟩ := hl
  simp only [localIC,if_true,gain] at hi
  unfold betaUp
  linarith [mul_nonneg (sub_nonneg.mpr hq.2) hn]

def directOK (c : Contract Ω) := ∀ w t, c.D w = some t → 0 ≤ t
theorem nonnegStop (d : Machine Ω) (c : Contract Ω) (hc : directOK c)
    (w : Ω) (t : ℝ) (h : stop d c w = some t) : 0 ≤ t := by
  unfold stop at h
  dsimp only at h
  split at h
  · rename_i he
    rw [← Option.some.inj h]
    apply le_csInf he
    rintro s (hs|hs)
    · exact hc w s hs
    · exact (d.jump w s hs).le
  · contradiction

theorem grossCap (d : Machine Ω) (hd : sample d) (c : Contract Ω)
    (hc : directOK c) (w : Ω) :
    net d true c w + terminal d true c w ≤ 1/2 := by
  obtain ⟨hr,hR,_,hup,hdown,_,h1,h2⟩ := hd
  have hn : net d true c w ≤ 0 := by
    apply integral_nonpos
    intro t
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    cases state d true w t <;> norm_num [hR,h1,h2]
  have ht : terminal d true c w ≤ 1/2 := by
    unfold terminal
    cases h : stop d c w with
    | none => norm_num
    | some t =>
      have hs := nonnegStop d c hc w t h
      have he : Real.exp (-d.r*t) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [hr]; linarith)
      have hv : outside d (state d true w t) ≤ 1/2 := by
        cases state d true w t <;> norm_num [outside,hr,hR,hdown,hup]
      exact (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans
        (by linarith)
  linarith

theorem localCap (d : Machine Ω) (hd : sample d) (P : Laws Ω) (c : Contract Ω)
    (hp : IsProbabilityMeasure (P true full c)) (hc : directOK c)
    (hl : localStart d P c) : profit d P true c full ≤ 0 := by
  letI := hp
  have hbeta : betaUp d = 1 := by
    obtain ⟨_,_,h1,h2,_,_,h3,_⟩ := hd
    norm_num [betaUp,h1,h2,h3]
  have ha : 1 ≤ ∫ w, paid d c w ∂P true full c := by
    have he := entryPrice d P c hl
    simpa [agent,kept,full,hbeta] using he
  have hint : Integrable (paid d c) (P true full c) := by
    by_contra he
    rw [integral_undef he] at ha
    norm_num at ha
  let f := fun w => net d true c w - paid d c w + terminal d true c w
  change (∫ w, f w ∂P true full c) ≤ 0
  by_cases hi : Integrable f (P true full c)
  · have hsum : (∫ w, f w + paid d c w ∂P true full c) ≤
        ∫ _w, (1/2:ℝ) ∂P true full c := by
      apply integral_mono (hi.add hint) (integrable_const _)
      intro w
      dsimp [f]
      linarith [grossCap d hd c hc w]
    rw [integral_add hi hint] at hsum
    simp at hsum
    rw [show (2:ℝ)⁻¹ = 1/2 by norm_num] at hsum
    linarith
  · rw [integral_undef hi]

theorem strictSeparation (d : Machine Ω) (hd : sample d) (P : Laws Ω)
    (hp : ∀ c, IsProbabilityMeasure (P true full c)) :
    (∀ i a, agent d P i (now Ω) a ≤ agent d P i (now Ω) full) ∧
    profit d P true (now Ω) full = 1/2 ∧
    (∀ c, directOK c → localStart d P c → profit d P true c full ≤ 0) := by
  refine ⟨globalIC d P,?_,fun c => localCap d hd P c (hp c)⟩
  rw [settlement d P true full (hp _)]
  obtain ⟨hr,hR,_,hu,hd,_,_,_⟩ := hd
  norm_num [outside,hr,hR,hu,hd]

#print axioms actualRates
#print axioms entryPrice
#print axioms nonnegStop
#print axioms grossCap
#print axioms localCap
#print axioms strictSeparation
end Search511
end


noncomputable section
namespace Search511
open MeasureTheory Set Filter
variable {Ω : Type} [MeasurableSpace Ω]

-- Only the stopped history is represented by Unit. There are no jumps in
-- (0,0]. This is NOT an assertion that an unstopped positive-rate chain
-- never jumps. The map from any underlying law to the stopped law is below.
def stoppedData : Machine Unit where
  r := 1
  R := 1
  μ := fun i a => if i = a then 1 else 2
  cost := fun _ => 1
  N := fun _ _ => 0
  marked := fun _ => ∅
  disc := zero_lt_one
  revenue := zero_lt_one
  origin := fun _ => rfl
  jump := fun _ _ h => False.elim h
  rates := by norm_num
  nonneg := fun _ => zero_le_one
def stoppedLaws : Laws Unit := fun _ _ _ => Measure.dirac ()
theorem lawAtTermination (P : Measure Ω) [IsProbabilityMeasure P] :
    Measure.map (fun _ : Ω => ()) P = Measure.dirac () := by
  ext B hB
  rw [Measure.map_apply measurable_const hB,Measure.dirac_apply' _ hB]
  by_cases h : () ∈ B <;> simp [h,Set.indicator]

-- Actual remaining income of the agent on the immediate-termination paths.
def remaining (d : Machine Ω) (i : Bool) (a : Act Ω) (t : ℝ) (w : Ω) :=
  (∫ s in Icc t 0, Real.exp (-d.r*(s-t)) ∂(now Ω).M w) +
    ∫ s in Icc t 0, Real.exp (-d.r*(s-t)) *
      (if a w s then 0 else d.cost (state d i w s))

theorem residualZero (d : Machine Ω) (i : Bool) (a : Act Ω) (t : ℝ) (ht : 0 ≤ t)
    (w : Ω) : remaining d i a t w = 0 := by
  rcases ht.eq_or_lt with he|he
  · subst t
    simp [remaining,now]
  · simp [remaining,Icc_eq_empty_of_lt he]

-- B_t is characterized against all events. The zero version is measurable
-- even in the trivial sigma algebra. Both W_t and W_{t-}+H_t equal zero.
def immediateIR (d : Machine Ω) (P : Laws Ω) :=
  ∀ i a t, 0 ≤ t → ∃ W H : Ω → ℝ, (∀ F : MeasurableSpace Ω, Measurable[F] W) ∧
    Integrable (remaining d i a t) (P i a (now Ω)) ∧
    (∀ A, (∫ w in A, remaining d i a t w ∂P i a (now Ω)) =
       ∫ w in A, W w + ((instant (now Ω) w t).toReal) ∂P i a (now Ω)) ∧
    ∀ w, W w = 0 ∧ H w = 0 ∧ 0 ≤ W w ∧ 0 ≤ W w + H w
theorem zeroPromises (d : Machine Ω) (P : Laws Ω) : immediateIR d P := by
  intro i a t ht
  have h : remaining d i a t = fun _ => 0 := funext (residualZero d i a t ht)
  refine ⟨fun _ => 0,fun _ => 0,fun _ => measurable_const,?_,?_,?_⟩
  · rw [h]
    exact integrable_zero _ _ _
  · intro A
    simp [h,instant,now]
  · simp

def netProfit (d : Machine Ω) (c : Contract Ω) (w : Ω) :=
  net d true c w - paid d c w + terminal d true c w

theorem immediateFinite (d : Machine Ω) (P : Laws Ω)
    (hp : IsProbabilityMeasure (P true full (now Ω))) :
    Integrable (netProfit d (now Ω)) (P true full (now Ω)) ∧
    ∀ i a, Integrable (fun w => paid d (now Ω) w + kept d i (now Ω) a w)
      (P i a (now Ω)) := by
  letI := hp
  have he : netProfit d (now Ω) = fun _ => outside d true := by
    funext w
    simp only [netProfit,net,paid,terminal,stopsNow,active]
    simp [state,d.origin,now]
  constructor
  · rw [he]
    exact integrable_const _
  intro i a
  simp only [paid,kept,stopsNow,active]
  simp [now]

theorem stoppedWitness :
    sample stoppedData ∧
    (∀ i a, IsProbabilityMeasure (stoppedLaws i a (now Unit))) ∧
    (∀ i a, agent stoppedData stoppedLaws i (now Unit) a ≤
      agent stoppedData stoppedLaws i (now Unit) full) ∧
    immediateIR stoppedData stoppedLaws ∧
    Integrable (netProfit stoppedData (now Unit)) (stoppedLaws true full (now Unit)) ∧
    profit stoppedData stoppedLaws true (now Unit) full = 1/2 ∧
    ¬localStart stoppedData stoppedLaws (now Unit) := by
  have hd : sample stoppedData := by simp [sample,stoppedData]
  have hp (i : Bool) (a : Act Unit) (c : Contract Unit) :
      IsProbabilityMeasure (stoppedLaws i a c) := by
    unfold stoppedLaws
    infer_instance
  refine ⟨hd,fun i a => hp i a _,globalIC _ _,zeroPromises _ _,
    (immediateFinite _ _ (hp _ _ _)).1,(strictSeparation _ hd _ (hp true full)).2.1,?_⟩
  intro h
  have h1 := entryPrice _ _ _ h
  rw [immediate] at h1
  norm_num [betaUp,stoppedData] at h1

-- Strict integrable case only. No use of the zero convention for divergence.
theorem integrableSeparation (d : Machine Ω) (hd : sample d) (P : Laws Ω)
    (c : Contract Ω) (hp : IsProbabilityMeasure (P true full c))
    (hc : directOK c) (hl : localStart d P c)
    (hi : Integrable (netProfit d c) (P true full c))
    (hm : Integrable (paid d c) (P true full c)) :
    profit d P true c full ≤ -(1/2) := by
  letI := hp
  have hbeta : betaUp d = 1 := by
    obtain ⟨_,_,h1,h2,_,_,h3,_⟩ := hd
    norm_num [betaUp,h1,h2,h3]
  have ha : 1 ≤ ∫ w, paid d c w ∂P true full c := by
    simpa [agent,kept,full,hbeta] using entryPrice d P c hl
  have hsum : (∫ w, netProfit d c w + paid d c w ∂P true full c) ≤
        ∫ _w, (1/2:ℝ) ∂P true full c := by
    apply integral_mono (hi.add hm) (integrable_const _)
    intro w
    dsimp [netProfit]
    linarith [grossCap d hd c hc w]
  have hconst : (∫ _w, (1/2:ℝ) ∂P true full c) = 1/2 := by simp
  rw [integral_add hi hm,hconst] at hsum
  change (∫ w, netProfit d c w ∂P true full c) ≤ -(1/2)
  linarith

#print axioms lawAtTermination
#print axioms residualZero
#print axioms zeroPromises
#print axioms immediateFinite
#print axioms stoppedWitness
#print axioms integrableSeparation
end Search511
end


noncomputable section
namespace Search511
open MeasureTheory Set
variable {Ω : Type} [MeasurableSpace Ω]

-- For a fixed initial state the complete public history through τ=0
-- consists exactly of the initial state and its observed jump count.
def publicAtZero (d : Machine Ω) (i : Bool) (w : Ω) : Bool × ℕ :=
  (state d i w 0,d.N w 0)
theorem observedStoppedLaw (d : Machine Ω) (i : Bool) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    Measure.map (publicAtZero d i) P =
      Measure.map (publicAtZero stoppedData i) (stoppedLaws i full (now Unit)) := by
  have hc : publicAtZero d i = fun _ => (i,0) := by
    funext w
    simp [publicAtZero,state,d.origin]
  have hu : publicAtZero stoppedData i = fun _ => (i,0) := by
    funext w
    simp [publicAtZero,state,stoppedData]
  rw [hc,hu]
  ext B hB
  rw [Measure.map_apply measurable_const hB,Measure.map_apply measurable_const hB]
  by_cases h : (i,(0:ℕ)) ∈ B <;> simp [h,stoppedLaws]

theorem globalCap (d : Machine Ω) (hd : sample d) (P : Laws Ω)
    (c : Contract Ω) (hp : IsProbabilityMeasure (P true full c))
    (hc : directOK c) (hi : Integrable (netProfit d c) (P true full c)) :
    profit d P true c full ≤ 1/2 := by
  letI := hp
  have hconst : (∫ _w, (1/2:ℝ) ∂P true full c) = 1/2 := by simp
  rw [← hconst]
  apply integral_mono hi (integrable_const _)
  intro w
  have ha : 0 ≤ paid d c w := by
    apply integral_nonneg
    intro t
    exact (Real.exp_pos _).le
  dsimp [netProfit]
  linarith [grossCap d hd c hc w]

theorem primitiveOptimum (d : Machine Ω) (hd : sample d) (P : Laws Ω)
    (hp : ∀ c, IsProbabilityMeasure (P true full c)) :
    IsGreatest {v | ∃ c : Contract Ω, directOK c ∧
      Integrable (netProfit d c) (P true full c) ∧
      (∀ i a, agent d P i c a ≤ agent d P i c full) ∧
      profit d P true c full = v} (1/2 : ℝ) ∧ immediateIR d P := by
  refine ⟨⟨⟨now Ω,?_,(immediateFinite d P (hp _)).1,globalIC d P,
    (strictSeparation d hd P hp).2.1⟩,?_⟩,zeroPromises d P⟩
  · intro w t ht
    exact (show (0:ℝ) = t from Option.some.inj ht).le
  rintro v ⟨c,hc,hi,_,rfl⟩
  exact globalCap d hd P c (hp c) hc hi

#print axioms observedStoppedLaw
#print axioms globalCap
#print axioms primitiveOptimum
end Search511
end


noncomputable section
namespace Search511
open MeasureTheory Set Filter
variable {Ω : Type} [MeasurableSpace Ω]

-- Full-effort variables in boundary, mark, participation and localIC.
-- preState is supplied as the left state, with the chosen pre-state map
-- z at time zero. The later-time path relation is unnecessary for an upper
-- bound since the inequality already follows from time zero.
structure Promise (Ω : Type) where
  W : Bool → Ω → ℝ → ℝ
  prior : Bool → Ω → ℝ → ℝ
  H : Bool → Ω → ℝ → ℝ
  preState : Bool → Ω → ℝ → Bool
def startBoundary (d : Machine Ω) (P : Laws Ω) (c : Contract Ω)
    (z : Bool → Bool) (b : Promise Ω) :=
  ∀ i, ∀ᵐ w ∂P i full c, b.preState i w 0 = z i ∧
    b.prior i w 0 = b.W i w 0 ∧ b.W i w 0 = agent d P i c full
def participation (P : Laws Ω) (c : Contract Ω) (b : Promise Ω) :=
  ∀ i t, 0 ≤ t → ∀ᵐ w ∂P i full c,
    0 ≤ b.W i w t ∧ 0 ≤ b.prior i w t + b.H i w t
def markedGain (c : Contract Ω) (b : Promise Ω) (i : Bool) (w : Ω) (t : ℝ) :=
  gain (c.q w t) (b.prior i w t) (b.H i w t)
def activeUntil (d : Machine Ω) (c : Contract Ω) (w : Ω) (t : ℝ) :=
  match stop d c w with
  | none => True
  | some u => t ≤ u
def localICAll (d : Machine Ω) (P : Laws Ω) (c : Contract Ω) (b : Promise Ω) :=
  ∀ i t, 0 ≤ t → ∀ᵐ w ∂P i full c, activeUntil d c w t →
    (b.preState i w t = true → betaUp d ≤ -markedGain c b i w t ∧
      betaUp d ≤ b.prior i w t) ∧
    (b.preState i w t = false → betaDown d ≤ markedGain c b i w t)
def fullIC (d : Machine Ω) (P : Laws Ω) (c : Contract Ω) :=
  ∀ i a, agent d P i c a ≤ agent d P i c full
def qRange (c : Contract Ω) :=
  ∀ w t, 0 ≤ t → c.q w t ∈ Icc 0 1

theorem submissionStart (d : Machine Ω) (P : Laws Ω) (c : Contract Ω)
    (hp : IsProbabilityMeasure (P true full c)) (hc : directOK c) (hq : qRange c)
    (b : Promise Ω) (hb : startBoundary d P c id b)
    (hi : participation P c b) (hl : localICAll d P c b) :
    localStart d P c := by
  letI := hp
  have hs (w : Ω) : activeUntil d c w 0 := by
    unfold activeUntil
    cases h : stop d c w with
    | none => trivial
    | some t => exact nonnegStop d c hc w t h
  obtain ⟨w,⟨hstate,hprior,hutil⟩,⟨hW,hH⟩,hlocal⟩ :=
    ((hb true).and ((hi true 0 le_rfl).and (hl true 0 le_rfl))).exists
  have hmark := ((hlocal (hs w)).1 hstate).1
  unfold markedGain at hmark
  rw [hprior,hutil] at hmark hH
  rw [hutil] at hW
  exact ⟨c.q w 0,b.H true w 0,hq w 0 le_rfl,hW,hH,hmark⟩

theorem submissionCap (d : Machine Ω) (hd : sample d) (P : Laws Ω)
    (c : Contract Ω) (hp : IsProbabilityMeasure (P true full c))
    (hc : directOK c) (hq : qRange c)
    (b : Promise Ω) (hb : startBoundary d P c id b)
    (hi : participation P c b) (hl : localICAll d P c b)
    (hn : Integrable (netProfit d c) (P true full c))
    (hm : Integrable (paid d c) (P true full c)) :
    profit d P true c full ≤ -(1/2) :=
  integrableSeparation d hd P c hp hc (submissionStart d P c hp hc hq b hb hi hl) hn hm

def zeroPromise (Ω : Type) : Promise Ω where
  W := fun _ _ _ => 0
  prior := fun _ _ _ => 0
  H := fun _ _ _ => 0
  preState := fun i _ _ => i

theorem completeAtStop (d : Machine Ω) (hd : sample d) (P : Laws Ω)
    (hp : IsProbabilityMeasure (P true full (now Ω))) :
    fullIC d P (now Ω) ∧
    startBoundary d P (now Ω) id (zeroPromise Ω) ∧
    participation P (now Ω) (zeroPromise Ω) ∧
    profit d P true (now Ω) full = 1/2 ∧
    ¬ ∃ b, startBoundary d P (now Ω) id b ∧ participation P (now Ω) b ∧
      localICAll d P (now Ω) b := by
  refine ⟨globalIC d P,?_,?_,?_,?_⟩
  · intro i
    exact eventually_of_forall (fun w => ⟨rfl,rfl,(immediate d P i full).symm⟩)
  · intro i t _
    exact eventually_of_forall (fun _ => ⟨le_rfl,by simp [zeroPromise]⟩)
  · rw [settlement _ _ _ _ hp]
    obtain ⟨hr,hR,_,hu,hd,_,_,_⟩ := hd
    norm_num [outside,hr,hR,hu,hd]
  rintro ⟨b,hb,hi,hl⟩
  have hdirect : directOK (now Ω) := fun _ t h => (show (0:ℝ) = t from Option.some.inj h).le
  have hq : qRange (now Ω) := fun _ _ _ => ⟨zero_le_one,le_rfl⟩
  have he := entryPrice d P _ (submissionStart d P _ hp hdirect hq b hb hi hl)
  rw [immediate] at he
  obtain ⟨_,_,h1,h2,_,_,h3,_⟩ := hd
  norm_num [betaUp,h1,h2,h3] at he

#print axioms submissionStart
#print axioms submissionCap
#print axioms completeAtStop
end Search511
end

