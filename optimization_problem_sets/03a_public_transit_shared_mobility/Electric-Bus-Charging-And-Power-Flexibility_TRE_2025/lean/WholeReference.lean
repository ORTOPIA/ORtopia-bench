import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  trips : Nat
  lines : Nat
  timeSlots : Nat
  scenarios : Nat
  aggregators : Nat
abbrev Trip (p : Parameter) := Fin p.trips
abbrev Node (p : Parameter) := Fin (p.lines+1)
abbrev Line (p : Parameter) := Fin p.lines
abbrev T (p : Parameter) := Fin p.timeSlots
abbrev W (p : Parameter) := Fin p.scenarios
abbrev G (p : Parameter) := Fin p.aggregators
structure Schedule (p : Parameter) where
  first : Trip p → Bool
  last : Trip p → Bool
  link : Trip p → Trip p → Bool
inductive Window | cyclic | tail | unmasked deriving DecidableEq
inductive Voltage | hard | physicalPenalty | signedPenalty deriving DecidableEq
structure Input (p : Parameter) where
  frozen : Schedule p
  start : Trip p → ℝ
  finish : Trip p → ℝ
  duration : Trip p → ℝ
  deadhead : Trip p → ℝ
  outbound : Trip p → ℝ
  inbound : Trip p → ℝ
  serviceEnergy : Trip p → ℝ
  outEnergy : Trip p → ℝ
  inEnergy : Trip p → ℝ
  transferEnergy : Trip p → Trip p → ℝ
  terminal : Trip p → Node p
  depot : Node p
  minute : T p → ℝ
  rating : Node p → ℝ
  bigM : ℝ
  unitPrice : ℝ
  lowEnergy : ℝ
  highEnergy : ℝ
  period : ℝ
  basePower : ℝ
  lowV : ℝ
  highV : ℝ
  sourceV : ℝ
  penalty : ℝ
  market : W p → T p → ℝ
  probability : W p → ℝ
  demandP : Node p → T p → ℝ
  demandQ : Node p → T p → ℝ
  compensation : Node p → T p → ℝ
  energyCap : Node p → ℝ
  powerCap : Node p → ℝ
  unmetPrice : Node p → ℝ
  pvCap : Node p → W p → T p → ℝ
  resistance : Line p → ℝ
  reactance : Line p → ℝ
  registered : G p → Node p → Bool
  shared : Bool
  window : Window
  voltage : Voltage
structure Response (p : Parameter) where
  cut : Node p → T p → ℝ
  restore : Node p → T p → ℝ
  unmet : Node p → ℝ
structure Plan (p : Parameter) where
  charge : Trip p → T p → ℝ -- selected layover or final depot opportunity
  offer : G p → W p → T p → ℝ
  response : G p → W p → Response p
  solar : Node p → W p → T p → ℝ
  capacitor : Node p → T p → ℝ
  voltage : Node p → W p → T p → ℝ
  active : Node p → W p → T p → ℝ
  reactive : Node p → W p → T p → ℝ
  current : Line p → W p → T p → ℝ
structure Decision (p : Parameter) extends Plan p where
  postService : Trip p → ℝ
  depotArrival : Trip p → ℝ
abbrev Value (_ : Parameter) := ℝ × ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def scheduleOK {p : Parameter} (d : Input p) (s : Schedule p) : Prop :=
  (∀ i, s.link i i=false ∧ bit (s.last i)+(∑ j, bit (s.link i j))=1 ∧
    bit (s.first i)+(∑ j, bit (s.link j i))=1) ∧
  ∀ i j, i ≠ j → d.finish i+d.duration i+d.deadhead i ≤ d.start j+d.bigM*(1-bit (s.link i j))
def procurement {p : Parameter} (d : Input p) (s : Schedule p) := ∑ i, d.unitPrice*bit (s.first i)
def site {p : Parameter} (d : Input p) (i : Trip p) := if d.frozen.last i then d.depot else d.terminal i
def inWindow {p : Parameter} (d : Input p) (i : Trip p) (t : T p) : Prop :=
  if d.frozen.last i then
    ∃ f, d.frozen.first f=true ∧ Relation.ReflTransGen (fun a b => d.frozen.link a b=true) f i ∧
      let returned := d.finish i+d.inbound i
      let finalMinute := d.period+d.start f-d.outbound f
      if d.window=.tail then returned ≤ d.minute t
      else (returned ≤ d.minute t ∧ d.minute t ≤ finalMinute) ∨
        (returned ≤ d.minute t+d.period ∧ d.minute t+d.period ≤ finalMinute)
  else ∃ j, d.frozen.link i j=true ∧ d.finish i+d.deadhead i ≤ d.minute t ∧ d.minute t ≤ d.start j-d.deadhead j
def busLoad {p : Parameter} (d : Input p) (a : Plan p) (b : Node p) (t : T p) :=
  ∑ i, if site d i=b then a.charge i t else 0
def within (lo x hi : ℝ) := lo ≤ x ∧ x ≤ hi
def energy {p : Parameter} (a : Plan p) (i : Trip p) := (∑ t, a.charge i t)/(p.timeSlots:ℝ)
def charging {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  let a := x.toPlan
  (∀ i t, 0 ≤ a.charge i t ∧ (inWindow d i t → a.charge i t ≤ d.rating (site d i)) ∧
    (d.window ≠ .unmasked → ¬inWindow d i t → a.charge i t=0)) ∧
  (d.shared=true → ∀ b t, busLoad d a b t ≤ d.rating b) ∧
  (∀ i, x.postService i ≤ d.highEnergy ∧
    (d.frozen.first i=true →
      let rest := d.highEnergy-d.outEnergy i-d.serviceEnergy i
      x.postService i ≤ rest ∧ within d.lowEnergy rest d.highEnergy) ∧
    (d.frozen.last i=true →
      let rest := x.postService i-d.inEnergy i
      x.depotArrival i ≤ rest ∧ within d.lowEnergy rest d.highEnergy ∧
        within d.lowEnergy (x.depotArrival i) d.highEnergy ∧ d.highEnergy ≤ x.depotArrival i+energy a i)) ∧
  ∀ i j, d.frozen.link i j=true →
    let added := x.postService i+energy a i
    let rest := added-d.transferEnergy i j-d.serviceEnergy j
    within d.lowEnergy added d.highEnergy ∧ within d.lowEnergy rest d.highEnergy ∧ x.postService j ≤ rest
def responseOK {p : Parameter} (d : Input p) (g : G p) (r : Response p) : Prop :=
  ∀ b, let cuts := ∑ t, r.cut b t
       let restores := ∑ t, r.restore b t
       let cap := ∑ t, d.energyCap b*d.demandP b t
       restores ≤ cuts ∧ r.unmet b=cuts-restores ∧ restores ≤ cap ∧ cuts ≤ cap ∧
        (∀ t, within 0 (r.cut b t) (d.powerCap b*d.demandP b t) ∧
          within 0 (r.restore b t) (d.powerCap b*d.demandP b t)) ∧
        (d.registered g b=false → r.unmet b=0 ∧ ∀ t, r.cut b t=0 ∧ r.restore b t=0)
def followerCost {p : Parameter} (d : Input p) (price : T p → ℝ) (g : G p) (r : Response p) :=
  ∑ t, ∑ b, bit (d.registered g b)*(r.cut b t*(d.compensation b t-price t)+d.unmetPrice b*r.unmet b)
def activeNet {p : Parameter} (d : Input p) (a : Plan p) (b : Node p) (w : W p) (t : T p) :=
  d.demandP b t+(∑ g, ((a.response g w).restore b t-(a.response g w).cut b t))-a.solar b w t+busLoad d a b t
def reactiveNet {p : Parameter} (d : Input p) (a : Plan p) (b : Node p) (t : T p) :=
  d.demandQ b t-a.capacitor b t
def feeder {p : Parameter} (d : Input p) (a : Plan p) : Prop :=
  (∀ b w t, within 0 (a.solar b w t) (d.pvCap b w t) ∧ a.voltage b w t ≤ d.highV ∧
    0 ≤ a.voltage b w t ∧ (d.voltage=.hard → d.lowV ≤ a.voltage b w t)) ∧
  (∀ w t, a.voltage 0 w t=d.sourceV ∧ a.active (Fin.last _) w t=activeNet d a (Fin.last _) w t/d.basePower ∧
    a.reactive (Fin.last _) w t=reactiveNet d a (Fin.last _) t/d.basePower) ∧
  ∀ (e : Line p) w t, let b := e.castSucc
                       let j := e.succ
                       let r := d.resistance e
                       let z := d.reactance e
                       let i := a.current e w t
                       let ap := a.active b w t
                       let aq := a.reactive b w t
                       0 ≤ i ∧ a.active j w t=ap-r*i-activeNet d a b w t/d.basePower ∧
                         a.reactive j w t=aq-z*i-reactiveNet d a b t/d.basePower ∧
                         a.voltage j w t=a.voltage b w t-2*(r*ap+z*aq)-(r^2+z^2)*i ∧
                         ap^2+aq^2 ≤ a.voltage b w t*i
def dispatchCost {p : Parameter} (d : Input p) (a : Plan p) :=
  ∑ w, d.probability w*(∑ t, ∑ b, (d.market w t*activeNet d a b w t +
    (∑ g, a.offer g w t*(a.response g w).cut b t)+d.penalty*(match d.voltage with
       | .hard => 0 | .physicalPenalty => max 0 (d.lowV-a.voltage b w t) | .signedPenalty => d.lowV-a.voltage b w t)))
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => 0 < p.timeSlots ∧ 0 < d.basePower ∧ 0 < d.period ∧ 0 < d.unitPrice ∧
    (∀ i, d.start i < d.finish i+d.duration i+d.deadhead i) ∧ (∀ t, 0 ≤ d.minute t ∧ d.minute t < d.period) ∧
    (∀ w, 0 ≤ d.probability w) ∧ (∑ w, d.probability w)=1 ∧ scheduleOK d d.frozen ∧
    ∀ s, scheduleOK d s → procurement d d.frozen ≤ procurement d s
  feasible := fun d x => charging d x ∧ feeder d x.toPlan ∧
    ∀ g w, let r := x.response g w
           responseOK d g r ∧ ∀ other, responseOK d g other →
             followerCost d (x.offer g w) g r ≤ followerCost d (x.offer g w) g other
  observe := fun _ x => x.toPlan
  value := fun d x => (procurement d d.frozen,dispatchCost d x.toPlan)
  sense := .min

end
end WholeReference
