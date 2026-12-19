import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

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
