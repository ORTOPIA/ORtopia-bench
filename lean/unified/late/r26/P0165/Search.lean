
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
-- Audited reusable declarations from the r19 local typed submission.

namespace ModelJudge
set_option autoImplicit false

inductive Sense where
  | min | max
  deriving DecidableEq, Repr

/-- I is the common space of possible inputs, P the business decisions with
    their identities and units, and V the exact reported objective value.
    Each model owns its raw decision type, which may include private auxiliaries. -/
structure Model (I P V : Type) where
  Raw : I → Type
  accepts : I → Prop
  feasible : (i : I) → Raw i → Prop
  observe : (i : I) → Raw i → P
  value : (i : I) → Raw i → V
  sense : Sense

end ModelJudge



namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  buses : Nat
  lines : Nat
  commNodes : Nat
  commEdges : Nat
  generators : Nat
  scenarios : Nat
  cycles : Nat
  polygon : Nat
abbrev Bus (p : Parameter) := Fin p.buses
abbrev Line (p : Parameter) := Fin p.lines
abbrev Comm (p : Parameter) := Fin p.commNodes
abbrev Wire (p : Parameter) := Fin p.commEdges
abbrev Gen (p : Parameter) := Fin p.generators
abbrev Edge (p : Parameter) := Sum (Line p) (Wire p)
abbrev Scenario (p : Parameter) := Fin p.scenarios
abbrev Phase := Fin 3
abbrev Axis := Bool -- false = real power, true = reactive power

structure Input (p : Parameter) where
  head : Line p → Bus p
  tail : Line p → Bus p
  wireHead : Wire p → Comm p
  wireTail : Wire p → Comm p
  dummy : Comm p
  controls : Finset (Comm p)
  genBus : Gen p → Bus p
  genControl : Gen p → Comm p
  switchControl : Line p → Comm p
  newEdge : Edge p → Bool
  hardenable : Edge p → Bool
  oldSwitch : Line p → Bool
  newSwitch : Line p → Bool
  transformer : Line p → Bool
  newGen : Gen p → Bool
  damaged : Scenario p → Edge p → Bool
  critical : Bus p → Bool
  cycle : Fin p.cycles → Finset (Line p)
  busPhase : Bus p → Finset Phase
  linePhase : Line p → Finset Phase
  genPhase : Gen p → Finset Phase
  buildCost : Edge p → ℝ
  hardCost : Edge p → ℝ
  switchCost : Line p → ℝ
  genCost : Gen p → ℝ
  cap : Gen p → Phase → Axis → ℝ
  demand : Bus p → Phase → Axis → ℝ
  criticalService : ℝ
  totalService : ℝ
  thermal : Line p → Phase → ℝ
  lowShare : Line p → ℝ
  highShare : Line p → ℝ
  lowVolt : Bus p → Phase → ℝ
  highVolt : Bus p → Phase → ℝ
  resist : Line p → Phase → Phase → ℝ
  react : Line p → Phase → Phase → ℝ
  rootThree : ℝ
  cosStep : ℝ
  sinStep : ℝ

-- n-fold rotation on the unit circle, including the degenerate K=1,2 cases.
def rotate (c s : ℝ) : Nat → ℝ × ℝ
  | 0 => (1,0)
  | n+1 => let v := rotate c s n; (v.1*c-v.2*s,v.1*s+v.2*c)
def polygonData (n : Nat) (c s : ℝ) : Prop :=
  0 < n ∧ ((n=1 ∧ c=1 ∧ s=0) ∨ (1 < n ∧ c^2+s^2=1 ∧ c < 1 ∧ 0 ≤ s ∧
    rotate c s n = (1,0) ∧ ∀ a b : ℝ, a^2+b^2=1 → a < 1 → 0 ≤ b → rotate a b n = (1,0) → a ≤ c))

structure Plan (p : Parameter) where
  build : Edge p → Bool
  harden : Edge p → Bool
  switch : Line p → Bool
  gen : Gen p → Bool
structure State (p : Parameter) where
  available : Edge p → Bool
  harden : Edge p → Bool
  switch : Edge p → Bool
  gen : Gen p → Bool
  active : Line p → Bool
  cycleEdge : Line p → Bool
  direction : Line p → Axis → Bool
  -- Flows at the tail are the negatives of the head-end flows (lossless).
  flow : Line p → Phase → Axis → ℝ
  generation : Gen p → Phase → Axis → ℝ
  served : Bus p → Phase → Axis → ℝ
  voltage : Bus p → Phase → ℝ
  commFlow : Wire p → ℝ
  connected : Comm p → ℝ
structure Decision (p : Parameter) where
  investment : Plan p
  state : Scenario p → State p
abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def box (a x b : ℝ) := a ≤ x ∧ x ≤ b
def asset {p : Parameter} (d : Input p) (x : Plan p) (s : Scenario p) (v : State p) : Prop :=
  (∀ e, (d.newEdge e = true → bit (v.available e) ≤ bit (x.build e)) ∧
    (d.newEdge e = false → x.build e = false ∧ (d.damaged s e = false → v.available e = true)) ∧
    (d.hardenable e = true → bit (v.harden e) ≤ bit (x.harden e)) ∧
    (d.hardenable e = false → x.harden e = false ∧ v.harden e = false) ∧
    (d.damaged s e = true → v.available e = v.harden e) ∧ bit (v.switch e) ≤ bit (v.available e)) ∧
  (∀ a, (d.newSwitch a = false → x.switch a = false) ∧
    (d.newSwitch a = true → bit (v.switch (.inl a)) ≤ bit (x.switch a)) ∧
    (d.newSwitch a = false → d.oldSwitch a = false → v.switch (.inl a) = false) ∧
    bit (v.active a) = bit (v.available (.inl a)) - bit (v.switch (.inl a))) ∧
  (∀ w, v.switch (.inr w) = false) ∧
  ∀ g, (d.newGen g = true → bit (v.gen g) ≤ bit (x.gen g)) ∧
    (d.newGen g = false → x.gen g = false ∧ v.gen g = true)

def powerBalance {p : Parameter} (d : Input p) (x : State p) : Prop :=
  (∀ i k a, (k ∉ d.busPhase i → x.served i k a = 0) ∧ (k ∈ d.busPhase i →
    box 0 (x.served i k a) (d.demand i k a) ∧
    (∑ g, if d.genBus g = i then x.generation g k a else 0) - x.served i k a =
    ∑ e, if d.head e = i then x.flow e k a else if d.tail e = i then -x.flow e k a else 0)) ∧
  (∀ g k a, (k ∉ d.genPhase g → x.generation g k a = 0) ∧ (k ∈ d.genPhase g →
    (a = false → 0 ≤ x.generation g k a) ∧ x.generation g k a ≤ d.cap g k a * bit (x.gen g) ∧
    x.generation g k a ≤ d.cap g k a * x.connected (d.genControl g))) ∧
  ∀ k a (criticalOnly : Bool), let use := fun i => k ∈ d.busPhase i ∧ (criticalOnly = false ∨ d.critical i = true)
    (if criticalOnly then d.criticalService else d.totalService) * (∑ i, if use i then d.demand i k a else 0)
      ≤ ∑ i, if use i then x.served i k a else 0

def control {p : Parameter} (d : Input p) (x : State p) : Prop :=
  (∀ i, let net := (∑ e, if d.wireTail e = i then x.commFlow e else 0) -
                        (∑ e, if d.wireHead e = i then x.commFlow e else 0)
        (i ∈ d.controls → net = x.connected i ∧ box 0 (x.connected i) 1) ∧
        (i ∉ d.controls → i ≠ d.dummy → net = 0)) ∧
  (∀ w, let b := (d.controls.card : ℝ)*bit (x.available (.inr w))
        box (-b) (x.commFlow w) b) ∧
  ∀ e, (d.newSwitch e = true ∨ d.oldSwitch e = true) → bit (x.switch (.inl e)) ≤ x.connected (d.switchControl e)

def topology {p : Parameter} (d : Input p) (x : State p) : Prop :=
  ∀ c, let edges := d.cycle c
       (∑ e ∈ edges, bit (x.cycleEdge e)) ≤ (edges.card : ℝ)-1 ∧
       ∀ e ∈ edges, ∀ f, ((d.head e = d.head f ∧ d.tail e = d.tail f) ∨
         (d.head e = d.tail f ∧ d.tail e = d.head f)) → bit (x.active f) ≤ bit (x.cycleEdge e)

def voltageDrop {p : Parameter} (d : Input p) (x : State p) (e : Line p) (k : Phase) : ℝ :=
  ∑ j ∈ d.linePhase e,
    let phase := (k.val+3-j.val)%3
    let c : ℝ := if phase = 0 then 1 else -1/2
    let s := if phase = 0 then 0 else if phase = 1 then -d.rootThree/2 else d.rootThree/2
    2*((c*d.resist e k j+s*d.react e k j)*x.flow e j false - (s*d.resist e k j-c*d.react e k j)*x.flow e j true)

def physics {p : Parameter} (d : Input p) (x : State p) : Prop :=
  (∀ i k, k ∈ d.busPhase i → box ((d.lowVolt i k)^2) (x.voltage i k) ((d.highVolt i k)^2)) ∧
  ∀ e k, (k ∉ d.linePhase e → ∀ a, x.flow e k a = 0) ∧ (k ∈ d.linePhase e →
    let i := d.head e
    let j := d.tail e
    let vm := max ((d.highVolt i k)^2-(d.lowVolt j k)^2) ((d.highVolt j k)^2-(d.lowVolt i k)^2)
    let openBound := vm*(1-bit (x.active e))
    box (-openBound) (x.voltage i k-x.voltage j k-voltageDrop d x e k) openBound ∧
    (∀ a, let f := x.flow e k a
          let b := bit (x.direction e a)
          let m := (∑ v, if k ∈ d.busPhase v then d.demand v k false else 0)*bit (x.active e)
          let total := ∑ r ∈ d.linePhase e, x.flow e r a
          box (-d.thermal e k*b) f (d.thermal e k*(1-b)) ∧ box (-m) f m ∧
          (d.transformer e = true →
            box ((d.lowShare e+(d.highShare e-d.lowShare e)*b)*total) ((d.linePhase e).card*f)
                ((d.highShare e+(d.lowShare e-d.highShare e)*b)*total))) ∧
    ∀ n : Fin p.polygon, let before := rotate d.cosStep d.sinStep n.val
                         let after := rotate d.cosStep d.sinStep (n.val+1)
                         let area := (after.2-before.2)*x.flow e k false - (after.1-before.1)*x.flow e k true
                         box (-(d.sinStep*d.thermal e k)) area (d.sinStep*d.thermal e k))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => polygonData p.polygon d.cosStep d.sinStep ∧ 0 ≤ d.rootThree ∧ d.rootThree^2=3 ∧
    (∀ e, d.head e ≠ d.tail e ∧ d.linePhase e ⊆ d.busPhase (d.head e) ∧ d.linePhase e ⊆ d.busPhase (d.tail e) ∧
      (d.transformer e = true → (d.linePhase e).Nonempty) ∧
      (d.newEdge (.inl e) = true → d.oldSwitch e = true) ∧ (d.oldSwitch e = true → d.newSwitch e = false) ∧
      ((d.oldSwitch e = true ∨ d.newSwitch e = true) → d.switchControl e ∈ d.controls)) ∧
    ∀ g, d.genControl g ∈ d.controls ∧ d.genPhase g ⊆ d.busPhase (d.genBus g)
  feasible := fun d x => (∀ e, d.newEdge e = false → x.investment.build e = false) ∧
    (∀ e, d.hardenable e = false → x.investment.harden e = false) ∧
    (∀ e, d.newSwitch e = false → x.investment.switch e = false) ∧ (∀ g, d.newGen g = false → x.investment.gen g = false) ∧
    ∀ s, let v := x.state s
         asset d x.investment s v ∧ powerBalance d v ∧ control d v ∧ topology d v ∧ physics d v
  observe := fun _ x => x.investment
  value := fun d x => let w := x.investment
                      (∑ e, (d.buildCost e * bit (w.build e) + d.hardCost e * bit (w.harden e))) +
                        (∑ e, d.switchCost e * bit (w.switch e)) + ∑ g, d.genCost g * bit (w.gen g)
  sense := .min

end
end WholeReference

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue (p : GParam) := WholeReference.Value p
end

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
open WholeReference Real
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {p : GParam}
-- The comparison needs only phase incidence and angle identities.
-- No transformer Nonempty hypothesis occurs in this input predicate.
def geometry (d : GInput p) :=
  polygonData p.polygon d.cosStep d.sinStep ∧ 0 ≤ d.rootThree ∧ d.rootThree^2=3 ∧
  (∀ e, d.head e ≠ d.tail e ∧ d.linePhase e ⊆ d.busPhase (d.head e) ∧
    d.linePhase e ⊆ d.busPhase (d.tail e)) ∧ True
def step (n : ℕ) := 2*π / n
theorem repeated (a : ℝ) (n : ℕ) : rotate (cos a) (sin a) n = (cos (n*a),sin (n*a)) := by
  induction n with
  | zero => simp [rotate]
  | succ n ih =>
    simp only [rotate,ih,Nat.cast_succ,add_mul,one_mul,Real.cos_add,Real.sin_add]
    exact Prod.ext rfl (add_comm _ _)


theorem uniqueStep {n : ℕ} {c s : ℝ} (h : polygonData n c s) :
    c = cos (step n) ∧ s = sin (step n) := by
  rcases h.2 with ⟨rfl,rfl,rfl⟩ | ⟨hn,hcs,hc,hs,hrep,hmax⟩
  · simp [step]
  have nn : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have eh : (n:ℝ)*step n = 2*π := mul_div_cancel₀ _ (ne_of_gt np)
  have st : 0 < step n := div_pos (mul_pos (by norm_num) pi_pos) np
  have pu : step n ≤ π := (div_le_iff np).mpr (by nlinarith [pi_pos])
  have ac : 0 < arccos c := arccos_pos.mpr hc
  have cu : cos (arccos c) = c := cos_arccos (by nlinarith [sq_nonneg s]) hc.le
  have su : sin (arccos c) = s := by rw [sin_arccos,show 1-c^2 = s^2 by linarith,sqrt_sq hs]
  have eq : cos ((n:ℝ)*arccos c) = 1 := by
    have a := repeated (arccos c) n
    rw [cu,su,hrep] at a
    exact congrArg Prod.fst a.symm
  have lb : step n ≤ arccos c := by
    by_contra! lt
    have ul := mul_lt_mul_of_pos_left lt np
    rw [eh] at ul
    have pos := mul_pos np ac
    exact pos.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) ul).mp eq)
  have h₁ := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) pu st
  rw [cos_zero] at h₁
  have h₂ := hmax (cos (step n)) (sin (step n)) (cos_sq_add_sin_sq _) h₁
    (sin_nonneg_of_nonneg_of_le_pi st.le pu) (by rw [repeated,eh,cos_two_pi,sin_two_pi])
  have he : step n = arccos c := by
    apply le_antisymm lb
    by_contra! lt
    have hl := cos_lt_cos_of_nonneg_of_le_pi st.le (arccos_le_pi c) lt
    rw [cu] at hl
    exact hl.not_le h₂
  rw [he,cu,su]; simp

def phi (k j : Phase) := -2*π*((k.val+3-j.val)%3:ℕ)/3
theorem trigPhase (d : GInput p) (hd : geometry d) (k j : Phase) :
    let q := (k.val+3-j.val)%3
    cos (phi k j) = (if q = 0 then 1 else -1/2) ∧
    sin (phi k j) = (if q = 0 then 0 else if q = 1 then -d.rootThree/2 else d.rootThree/2) := by
  have r : Real.sqrt 3 = d.rootThree := by rw [← hd.2.2.1,sqrt_sq hd.2.1]
  have a : cos (-2*π/3) = -1/2 ∧ sin (-2*π/3) = -(d.rootThree/2) := by
    rw [show -2*π/3 = -(π-π/3) by ring,cos_neg,sin_neg,cos_pi_sub,sin_pi_sub,cos_pi_div_three,sin_pi_div_three,r]
    constructor <;> ring
  have b : cos (-2*π*2/3) = -1/2 ∧ sin (-2*π*2/3) = d.rootThree/2 := by
    rw [show -2*π*2/3 = π-π/3-2*π by ring,cos_sub_two_pi,sin_sub_two_pi,cos_pi_sub,sin_pi_sub,cos_pi_div_three,sin_pi_div_three,r]
    constructor <;> ring
  have hv := Nat.mod_lt (k.val+3-j.val) (by decide : 0 < 3)
  have ha : (k.val+3-j.val)%3 = 0 ∨ (k.val+3-j.val)%3 = 1 ∨ (k.val+3-j.val)%3 = 2 := by omega
  rcases ha with h | h | h
  · simp [phi,h]
  · simpa only [phi,h,Nat.cast_one,mul_one,if_true,if_neg (by decide : (1:ℕ) ≠ 0),neg_div] using a
  · simpa only [phi,h,Nat.cast_ofNat,if_neg (by decide : (2:ℕ) ≠ 0),if_neg (by decide : (2:ℕ) ≠ 1)] using b


abbrev LocalEdges (p : GParam) := Fin p.cycles → Line p → Bool
def parallel (d : GInput p) (e f : Line p) :=
  (d.head e = d.head f ∧ d.tail e = d.tail f) ∨ (d.head e = d.tail f ∧ d.tail e = d.head f)
def everyCycle (d : GInput p) (x : State p) (q : LocalEdges p) :=
  ∀ c, (∑ e ∈ d.cycle c, bit (q c e)) ≤ ((d.cycle c).card : ℝ)-1 ∧
    ∀ e ∈ d.cycle c, ∀ f, parallel d e f → bit (x.active f) ≤ bit (q c e)
def common (d : GInput p) (x : State p) (e : Line p) := decide (∃ f, parallel d e f ∧ x.active f = true)
def compress (d : GInput p) (x : State p) : State p := {x with cycleEdge := common d x}
theorem cycleOk (d : GInput p) (x : State p) (q : LocalEdges p) (h : everyCycle d x q) :
    topology d (compress d x) := by
  intro c
  constructor
  · refine le_trans (Finset.sum_le_sum ?_) (h c).1
    intro e he
    by_cases a : ∃ f, parallel d e f ∧ x.active f = true
    · obtain ⟨f,b,t⟩ := a
      have m := (h c).2 e he f b
      have hx : common d x e = true := decide_eq_true ⟨f,b,t⟩
      rw [t] at m
      simpa only [compress,hx] using m
    · cases r : q c e <;> simp [compress,common,a,bit]
  · intro e he f b
    by_cases h : x.active f = true
    · have hx : common d x e = true := decide_eq_true ⟨f,b,h⟩
      simp [compress,hx,h]
    · cases z : common d x e <;> simp [compress,z,bit,h]

abbrev OtherEnd (p : GParam) := Line p → Phase → Axis → ℝ
def negative (x : State p) : OtherEnd p := fun e k a => -x.flow e k a
def thermalAt (n : ℕ) (m : ℕ) (P Q : ℝ) :=
  (sin (((m:ℝ)+1)*step n) - sin (m*step n)) * P - (cos (((m:ℝ)+1)*step n) - cos (m*step n)) * Q
def areaAt (d : GInput p) (x : State p) (e : Line p) (k : Phase) (m : ℕ) :=
  let u := rotate d.cosStep d.sinStep m
  let v := rotate d.cosStep d.sinStep (m+1)
  (v.2-u.2)*x.flow e k false - (v.1-u.1)*x.flow e k true
theorem twoEnds (d : GInput p) (hd : geometry d) (x : State p) (e : Line p) (k : Phase) (m : ℕ) :
    box (-(d.sinStep*d.thermal e k)) (areaAt d x e k m) (d.sinStep*d.thermal e k) ↔
    thermalAt p.polygon m (x.flow e k false) (x.flow e k true) ≤ sin (step p.polygon)*d.thermal e k ∧
    thermalAt p.polygon m (negative x e k false) (negative x e k true) ≤ sin (step p.polygon)*d.thermal e k := by
  have a := uniqueStep hd.1
  simp only [areaAt,a.1,a.2,repeated,Nat.cast_succ,thermalAt,negative,box]
  constructor <;> rintro ⟨r,s⟩ <;> constructor <;> linarith

def dropAt (d : GInput p) (x : State p) (e : Line p) (k : Phase) : ℝ :=
  ∑ j ∈ d.linePhase e,
    ((2*(cos (phi k j)*d.resist e k j+sin (phi k j)*d.react e k j))*x.flow e j false -
    (2*(sin (phi k j)*d.resist e k j-cos (phi k j)*d.react e k j))*x.flow e j true)

theorem phasor (d : GInput p) (hd : geometry d) (x : State p) (e : Line p) (k : Phase) :
    dropAt d x e k = voltageDrop d x e k := by
  unfold dropAt voltageDrop
  apply Finset.sum_congr rfl
  intro j _
  have z := trigPhase d hd k j
  rw [z.1,z.2]
  ring


def balances (d : GInput p) (x : State p) (other : OtherEnd p) : Prop :=
  (∀ i k a, (k ∉ d.busPhase i → x.served i k a = 0) ∧ (k ∈ d.busPhase i →
    box 0 (x.served i k a) (d.demand i k a) ∧
    (∑ g, if d.genBus g = i then x.generation g k a else 0) - x.served i k a =
    ∑ e, if d.head e = i then x.flow e k a else if d.tail e = i then other e k a else 0)) ∧
  (∀ g k a, (k ∉ d.genPhase g → x.generation g k a = 0) ∧ (k ∈ d.genPhase g →
    (a = false → 0 ≤ x.generation g k a) ∧ x.generation g k a ≤ d.cap g k a * bit (x.gen g) ∧
    x.generation g k a ≤ d.cap g k a * x.connected (d.genControl g))) ∧
  ∀ k a (criticalOnly : Bool), let use := fun i => k ∈ d.busPhase i ∧ (criticalOnly = false ∨ d.critical i = true)
    (if criticalOnly then d.criticalService else d.totalService) * (∑ i, if use i then d.demand i k a else 0)
      ≤ ∑ i, if use i then x.served i k a else 0

def electrical (d : GInput p) (x : State p) (other : OtherEnd p) : Prop :=
  (∀ i k, k ∈ d.busPhase i → box ((d.lowVolt i k)^2) (x.voltage i k) ((d.highVolt i k)^2)) ∧
  ∀ e k, (k ∉ d.linePhase e → ∀ a, x.flow e k a = 0) ∧ (k ∈ d.linePhase e →
    let i := d.head e
    let j := d.tail e
    let vm := max ((d.highVolt i k)^2-(d.lowVolt j k)^2) ((d.highVolt j k)^2-(d.lowVolt i k)^2)
    let openBound := vm*(1-bit (x.active e))
    box (-openBound) (x.voltage i k-x.voltage j k-dropAt d x e k) openBound ∧
    (∀ a, let f := x.flow e k a
          let b := bit (x.direction e a)
          let m := (∑ v, if k ∈ d.busPhase v then d.demand v k false else 0)*bit (x.active e)
          let total := ∑ r ∈ d.linePhase e, x.flow e r a
          box (-d.thermal e k*b) f (d.thermal e k*(1-b)) ∧ (box (-m) f m ∧ box (-m) (other e k a) m) ∧
          (d.transformer e = true →
            box (d.lowShare e*total+(d.highShare e-d.lowShare e)*b*total) ((d.linePhase e).card*f)
                (d.highShare e*total+(d.lowShare e-d.highShare e)*b*total))) ∧
    ∀ n : Fin p.polygon,
      thermalAt p.polygon n.val (x.flow e k false) (x.flow e k true) ≤ sin (step p.polygon)*d.thermal e k ∧
      thermalAt p.polygon n.val (other e k false) (other e k true) ≤ sin (step p.polygon)*d.thermal e k)

theorem reflectBound (m f : ℝ) : (box (-m) f m ∧ box (-m) (-f) m) ↔ box (-m) f m := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  exact ⟨neg_le_neg h.2,by linarith [h.1]⟩

theorem gridEq (d : GInput p) (hd : geometry d) (x : State p) :
    electrical d x (negative x) ↔ physics d x := by
  unfold electrical physics
  refine and_congr Iff.rfl (forall_congr' fun e => forall_congr' fun k =>
    and_congr Iff.rfl (imp_congr_right fun hk => ?_))
  rw [phasor d hd x e k]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · refine forall_congr' fun a => ?_
    simp only [negative,reflectBound,add_mul]
  · exact forall_congr' fun n => (twoEnds d hd x e k n.val).symm

def reset (d : GInput p) (x : State p) : State p :=
  {x with voltage := fun i k => if k ∈ d.busPhase i then x.voltage i k else 0}
theorem resetPhysics (d : GInput p) (hd : geometry d) (x : State p) (h : physics d x) :
    physics d (reset d x) := by
  constructor
  · intro i k hk; simpa only [reset,hk,if_true] using h.1 i k hk
  · intro e k
    refine ⟨(h.2 e k).1,?_⟩
    intro hk
    have aa := (hd.2.2.2.1 e).2.1 hk
    have bb := (hd.2.2.2.1 e).2.2 hk
    simp only [reset,aa,bb,if_true]
    exact (h.2 e k).2 hk


def project (d : GInput p) (b : Plan p) :=
  (∀ e, d.newEdge e = false → b.build e = false) ∧
  (∀ e, d.hardenable e = false → b.harden e = false) ∧
  (∀ e, d.newSwitch e = false → b.switch e = false) ∧
  (∀ g, d.newGen g = false → b.gen g = false)
def invoice (d : GInput p) (b : Plan p) :=
  (∑ e, if d.newEdge e then d.buildCost e * bit (b.build e) else 0) +
    (∑ e, if d.hardenable e then d.hardCost e * bit (b.harden e) else 0) +
    (∑ e, if d.newSwitch e then d.switchCost e * bit (b.switch e) else 0) +
    ∑ g, if d.newGen g then d.genCost g * bit (b.gen g) else 0

theorem bill (d : GInput p) (x : Decision p) (h : project d x.investment) :
    invoice d x.investment = (gold p).value d x := by
  have e1 : ∀ e, (if d.newEdge e then d.buildCost e * bit (x.investment.build e) else 0) =
      d.buildCost e * bit (x.investment.build e) := by
    intro e; cases z : d.newEdge e <;> simp [h.1 e,bit,z]
  have e2 : ∀ e, (if d.hardenable e then d.hardCost e * bit (x.investment.harden e) else 0) =
      d.hardCost e * bit (x.investment.harden e) := by
    intro e; cases z : d.hardenable e <;> simp [h.2.1 e,bit,z]
  have e3 : ∀ e, (if d.newSwitch e then d.switchCost e * bit (x.investment.switch e) else 0) =
      d.switchCost e * bit (x.investment.switch e) := by
    intro e; cases z : d.newSwitch e <;> simp [h.2.2.1 e,bit,z]
  have e4 : ∀ e, (if d.newGen e then d.genCost e * bit (x.investment.gen e) else 0) =
      d.genCost e * bit (x.investment.gen e) := by
    intro e; cases z : d.newGen e <;> simp [h.2.2.2 e,bit,z]
  simp only [invoice,e1,e2,e3,e4,← Finset.sum_add_distrib]
  rfl

structure Paper (p : GParam) where
  build : Plan p
  stages : Scenario p → State p
  cycles : Scenario p → LocalEdges p
  ends : Scenario p → OtherEnd p

def raw (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => Paper p
  accepts := (gold p).accepts
  feasible := fun d y => project d y.build ∧ ∀ s,
    let v := y.stages s
    let f := y.ends s
    asset d y.build s v ∧ balances d v f ∧ control d v ∧ everyCycle d v (y.cycles s) ∧
      electrical d v f ∧ (∀ e k a, v.flow e k a + f e k a = 0) ∧
      (∀ i k, k ∉ d.busPhase i → v.voltage i k = 0)
  observe := fun _ y => y.build
  value := fun d y => invoice d y.build
  sense := .min


theorem projectAll (d : GInput p) (hd : geometry d) (B : GPlan p) (v : ℝ) :
    (∃ x : Decision p, (gold p).feasible d x ∧ x.investment = B ∧ (gold p).value d x = v) ↔
    (∃ y : Paper p, (raw p).feasible d y ∧ y.build = B ∧ (raw p).value d y = v) := by
  constructor
  · rintro ⟨x,h,hx,hv⟩
    let y : Paper p := ⟨x.investment,fun s => reset d (x.state s),fun s _ => (x.state s).cycleEdge,fun s => negative (x.state s)⟩
    have hp : project d x.investment := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
    refine ⟨y,⟨hp,?_⟩,hx,(bill d x hp).trans hv⟩
    intro s
    obtain ⟨a,b,c,g,m⟩ := h.2.2.2.2 s
    refine ⟨a,b,c,g,(gridEq d hd _).mpr (resetPhysics d hd _ m),?_,?_⟩
    · intro e k r; exact add_right_neg _
    · intro i k h; exact if_neg h
  · rintro ⟨y,h,hy,hv⟩
    let z : Decision p := ⟨y.build,fun s => compress d (y.stages s)⟩
    refine ⟨z,⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,?_⟩,hy,(bill d z h.1).symm.trans hv⟩
    intro s
    obtain ⟨a,b,c,g,m,f,_⟩ := h.2 s
    have neg : y.ends s = negative (y.stages s) := by
      funext e k r; exact eq_neg_of_add_eq_zero_right (f e k r)
    rw [neg] at b m
    exact ⟨a,b,c,cycleOk d (y.stages s) _ g,(gridEq d hd _).mp m⟩

end


noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 7000000
variable {p : GParam}
def padded (d : GInput p) := ∀ i k a, k ∉ d.busPhase i → d.demand i k a = 0
def reference (p : GParam) := {model p with
  accepts := fun d => (model p).accepts d ∧ padded d}
def allBalances (d : GInput p) (x : State p) (other : OtherEnd p) : Prop :=
  (∀ i k a, (k ∉ d.busPhase i → x.served i k a = 0) ∧ (k ∈ d.busPhase i →
    box 0 (x.served i k a) (d.demand i k a) ∧
    (∑ g, if d.genBus g = i then x.generation g k a else 0) - x.served i k a =
    ∑ e, if d.head e = i then x.flow e k a else if d.tail e = i then other e k a else 0)) ∧
  (∀ g k a, (k ∉ d.genPhase g → x.generation g k a = 0) ∧ (k ∈ d.genPhase g →
    (a = false → 0 ≤ x.generation g k a) ∧ x.generation g k a ≤ d.cap g k a * bit (x.gen g) ∧
    x.generation g k a ≤ d.cap g k a * x.connected (d.genControl g))) ∧
  ∀ k a (criticalOnly : Bool), let use := fun i => (criticalOnly = false ∨ d.critical i = true)
    (if criticalOnly then d.criticalService else d.totalService) * (∑ i, if use i then d.demand i k a else 0)
      ≤ ∑ i, if use i then x.served i k a else 0


def allPhases (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => Paper p
  accepts := (gold p).accepts
  feasible := fun d y => project d y.build ∧ ∀ s,
    let v := y.stages s
    let f := y.ends s
    asset d y.build s v ∧ allBalances d v f ∧ control d v ∧ everyCycle d v (y.cycles s) ∧
      electrical d v f ∧ (∀ e k a, v.flow e k a + f e k a = 0) ∧
      (∀ i k, k ∉ d.busPhase i → v.voltage i k = 0)
  observe := fun _ y => y.build
  value := fun d y => invoice d y.build
  sense := .min


lemma totals (d : GInput p) (k : Phase) (u : Bus p → ℝ)
    (no : ∀ i, k ∉ d.busPhase i → u i = 0) (b : Bool) :
    (∑ i, if k ∈ d.busPhase i ∧ (b = false ∨ d.critical i = true) then u i else 0) =
    ∑ i, if b = false ∨ d.critical i = true then u i else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : k ∈ d.busPhase i
  · simp [hi]
  · simp [hi,no i hi]
lemma all_iff (d : GInput p) (h : padded d) (x : State p) (e : OtherEnd p) :
    balances d x e ↔ allBalances d x e := by
  unfold balances allBalances
  refine and_congr_right (fun f => and_congr_right (fun _ => ?_))
  refine forall_congr' (fun k => forall_congr' (fun a => forall_congr' (fun b => ?_)))
  dsimp only
  rw [totals d k (fun i => d.demand i k a) (fun i => h i k a) b,
      totals d k (fun i => x.served i k a) (fun i => (f i k a).1) b]
lemma matchAll (d : GInput p) (h : padded d) (y : Paper p) :
    (raw p).feasible d y ↔ (allPhases p).feasible d y := by
  dsimp only [raw,allPhases]
  simp only [all_iff d h]

-- connectionBounds is imposed at both ends for every phase, including
-- absent phases. Use the actual sum of active demand also for reactive flow.
def lineBoxes (d : GInput p) (x : State p) (z : OtherEnd p) :=
  ∀ e k a, let b := (∑ i, d.demand i k false)*bit (x.active e)
           box (-b) (x.flow e k a) b ∧ box (-b) (z e k a) b
theorem recoverBoxes (d : GInput p) (hd : padded d)
    (nonneg : ∀ i k, 0 ≤ d.demand i k false)
    (x : State p) (z : OtherEnd p) (h : electrical d x z)
    (ends : ∀ e k a, x.flow e k a + z e k a=0) : lineBoxes d x z := by
  intro e k a
  dsimp only
  by_cases present : k ∈ d.linePhase e
  · have eq : (∑ i, if k ∈ d.busPhase i then d.demand i k false else 0) = ∑ i, d.demand i k false := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : k ∈ d.busPhase i
      · exact if_pos hi
      · rw [if_neg hi,hd i k false hi]
    have prop := (((h.2 e k).2 present).2.1 a).2.1
    rw [eq] at prop
    exact prop
  · have zero := (h.2 e k).1 present a
    have nz := ends e k a
    rw [zero,zero_add] at nz
    rw [zero,nz]
    have nn := mul_nonneg (Finset.sum_nonneg (s:=Finset.univ)
      (fun i _ => nonneg i k)) (show 0 ≤ bit (x.active e) by unfold bit; split <;> norm_num)
    exact ⟨⟨neg_nonpos.mpr nn,nn⟩,⟨neg_nonpos.mpr nn,nn⟩⟩
def manuscript (d : GInput p) (y : Paper p) :=
  (allPhases p).feasible d y ∧ ∀ s, lineBoxes d (y.stages s) (y.ends s)
theorem exactInvestment (d : GInput p) (hg : geometry d) (hd : padded d)
    (nonneg : ∀ i k, 0 ≤ d.demand i k false) (B : GPlan p) (v : ℝ) :
    (∃ x : Decision p, (gold p).feasible d x ∧ x.investment=B ∧ (gold p).value d x=v) ↔
    ∃ y : Paper p, manuscript d y ∧ y.build=B ∧ invoice d y.build=v := by
  rw [projectAll d hg]
  constructor
  · rintro ⟨y,h,hy,hv⟩
    refine ⟨y,⟨(matchAll d hd y).mp h,?_⟩,hy,hv⟩
    intro s
    obtain ⟨_,_,_,_,m,f,_⟩ := h.2 s
    exact recoverBoxes d hd nonneg _ _ m f
  · rintro ⟨y,h,hy,hv⟩
    exact ⟨y,(matchAll d hd y).mpr h.1,hy,hv⟩
#print axioms exactInvestment
end R15
end

namespace R23Grid
noncomputable section
open WholeReference R15
variable {p : GParam}
def sourceData (d : GInput p) :=
  geometry d ∧ (∀ e, d.newEdge (.inl e)=true → d.oldSwitch e=true) ∧
  (∀ g, d.genPhase g ⊆ d.busPhase (d.genBus g)) ∧
  (∀ g, d.genControl g ∈ d.controls) ∧
  (∀ e, (d.oldSwitch e=true ∨ d.newSwitch e=true) → d.switchControl e ∈ d.controls) ∧
  (∀ i k, k ∉ d.busPhase i → d.lowVolt i k=0 ∧ d.highVolt i k=0 ∧ ∀ a, d.demand i k a=0) ∧
  (∀ g k, k ∉ d.genPhase g → ∀ a, d.cap g k a=0) ∧
  (∀ e k, k ∉ d.linePhase e → d.thermal e k=0) ∧
  ∀ e k j, (k ∉ d.linePhase e ∨ j ∉ d.linePhase e) → d.resist e k j=0 ∧ d.react e k j=0
theorem netInvestment (d : GInput p) (hd : sourceData d) (B : GPlan p) (v : ℝ) :
    (∃ x : Decision p, (gold p).feasible d x ∧ x.investment=B ∧ (gold p).value d x=v) ↔
    ∃ y : Paper p, manuscript d y ∧ y.build=B ∧ invoice d y.build=v := by
  have pad : padded d := fun i k a h => (hd.2.2.2.2.2.1 i k h).2.2 a
  rw [projectAll d hd.1]
  constructor
  · rintro ⟨y,h,hy,hv⟩
    refine ⟨y,⟨(matchAll d pad y).mp h,?_⟩,hy,hv⟩
    intro s
    obtain ⟨_,b,_,_,m,f,_⟩ := h.2 s
    have nn (i : Bus p) (k : Phase) : 0 ≤ d.demand i k false := by
      by_cases hi : k ∈ d.busPhase i
      · have e := ((b.1 i k false).2 hi).1
        exact e.1.trans e.2
      · exact le_of_eq (pad i k false hi).symm
    exact recoverBoxes d pad nn _ _ m f
  · rintro ⟨y,h,hy,hv⟩
    exact ⟨y,(matchAll d pad y).mpr h.1,hy,hv⟩
#print axioms netInvestment
end
end R23Grid

namespace Mesh26
open WholeReference Real R15 R23Grid
noncomputable section
set_option maxHeartbeats 4500000

theorem polygon (n : ℕ) (hn : 0 < n) :
    polygonData n (cos (step n)) (sin (step n)) := by
  refine ⟨hn,?_⟩
  by_cases one : n = 1
  · exact Or.inl (by simp [one,step])
  have hn : 1 < n := by omega
  have nn : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have eh : (n:ℝ)*step n = 2*π := mul_div_cancel₀ _ (ne_of_gt np)
  have st : 0 < step n := div_pos (mul_pos (by norm_num) pi_pos) np
  have pu : step n ≤ π := (div_le_iff np).mpr (by nlinarith [pi_pos])
  have h₁ := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) pu st
  rw [cos_zero] at h₁
  refine Or.inr ⟨hn,cos_sq_add_sin_sq _,h₁,sin_nonneg_of_nonneg_of_le_pi st.le pu,
     by rw [repeated,eh,cos_two_pi,sin_two_pi],?_⟩
  intro c s hcs hc hs hrep
  have ac : 0 < arccos c := arccos_pos.mpr hc
  have cu : cos (arccos c) = c := cos_arccos (by nlinarith [sq_nonneg s]) hc.le
  have su : sin (arccos c) = s := by rw [sin_arccos,show 1-c^2 = s^2 by linarith,sqrt_sq hs]
  have eq : cos ((n:ℝ)*arccos c) = 1 := by
    have a := repeated (arccos c) n
    rw [cu,su,hrep] at a
    exact congrArg Prod.fst a.symm
  have lb : step n ≤ arccos c := by
    by_contra! lt
    have ul := mul_lt_mul_of_pos_left lt np
    rw [eh] at ul
    have pos := mul_pos np ac
    exact pos.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) ul).mp eq)
  rcases lb.eq_or_lt with hh|hh
  · exact le_of_eq (by rw [hh,cu])
  · have h := cos_lt_cos_of_nonneg_of_le_pi st.le (arccos_le_pi c) hh
    rw [cu] at h
    exact h.le

theorem uniqueEncoding (n : ℕ) (hn : 0 < n) :
    ∃! r : ℝ × ℝ, polygonData n r.1 r.2 := by
  refine ⟨(cos (step n),sin (step n)),polygon n hn,?_⟩
  intro y hy
  exact Prod.ext (uniqueStep hy).1 (uniqueStep hy).2

variable {p : GParam}
def encoded (d : GInput p) : GInput p := {d with
  cosStep := cos (step p.polygon), sinStep := sin (step p.polygon),
  rootThree := sqrt 3}
def primitive (d : GInput p) :=
  0 < p.polygon ∧
  (∀ e, d.head e ≠ d.tail e ∧ d.linePhase e ⊆ d.busPhase (d.head e) ∧
     d.linePhase e ⊆ d.busPhase (d.tail e)) ∧
  (∀ e, d.newEdge (.inl e)=true → d.oldSwitch e=true) ∧
  (∀ g, d.genPhase g ⊆ d.busPhase (d.genBus g)) ∧
  (∀ g, d.genControl g ∈ d.controls) ∧
  (∀ e, (d.oldSwitch e=true ∨ d.newSwitch e=true) → d.switchControl e ∈ d.controls) ∧
  (∀ i k, k ∉ d.busPhase i → d.lowVolt i k=0 ∧ d.highVolt i k=0 ∧ ∀ a, d.demand i k a=0) ∧
  (∀ g k, k ∉ d.genPhase g → ∀ a, d.cap g k a=0) ∧
  (∀ e k, k ∉ d.linePhase e → d.thermal e k=0) ∧
  ∀ e k j, (k ∉ d.linePhase e ∨ j ∉ d.linePhase e) → d.resist e k j=0 ∧ d.react e k j=0

theorem allMeshes (d : GInput p) (hd : primitive d) (B : GPlan p) (v : ℝ) :
    (∃ x : Decision p, (gold p).feasible (encoded d) x ∧ x.investment=B ∧
       (gold p).value (encoded d) x=v) ↔
    ∃ y : Paper p, manuscript (encoded d) y ∧ y.build=B ∧ invoice (encoded d) y.build=v := by
  exact netInvestment (encoded d) ⟨⟨polygon _ hd.1,sqrt_nonneg _,sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    hd.2.1,trivial⟩,hd.2.2⟩ B v
#print axioms polygon
#print axioms uniqueEncoding
#print axioms allMeshes
end
end Mesh26
