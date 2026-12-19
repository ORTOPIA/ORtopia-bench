import ModelJudge
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

abbrev Dir := Fin 2
abbrev Class := Fin 3
structure Parameter where
  extraStations : Nat
  trains : Dir → Nat
  scenarios : Nat
  demandPeriods : Nat

abbrev Station (p : Parameter) := Fin (p.extraStations+2)
abbrev Train (p : Parameter) (d : Dir) := Fin (p.trains d)
abbrev Scenario (p : Parameter) := Fin p.scenarios
structure Input (p : Parameter) where
  shortStart : Dir → Station p
  shortEnd : Dir → Station p
  depot : Dir → Station p → Bool
  run : Dir → Station p → ℝ
  stop : Dir → Station p → ℝ
  lowStart : (d : Dir) → Train p d → ℝ
  highStart : (d : Dir) → Train p d → ℝ
  minHeadway : ℝ
  maxHeadway : ℝ
  minTurn : ℝ
  maxTurn : ℝ
  fleet : Nat
  capacity : ℝ
  probability : Scenario p → ℝ
  beginPeriod : Fin p.demandPeriods → ℝ
  endPeriod : Fin p.demandPeriods → ℝ
  rate : Scenario p → Dir → Station p → Station p → Fin p.demandPeriods → ℝ
  sensitivity : ℝ
  transferScale : ℝ
  highLoad : ℝ
  lowLoad : ℝ
  underuse : ℝ
  weight : Fin 3 → ℝ
  scale : Fin 3 → ℝ

abbrev Pax (p : Parameter) := Scenario p → (d : Dir) → Train p d → Station p → Station p → Class → ℝ
abbrev Riders (p : Parameter) := Scenario p → (d : Dir) → Train p d → Station p → Station p → ℝ
structure Plan (p : Parameter) where
  start : (d : Dir) → Train p d → ℝ
  short : (d : Dir) → Train p d → Bool
  turn : (a b : Dir) → Train p a → Train p b → Bool
  board : Pax p
structure Decision (p : Parameter) extends Plan p where
  queue : Pax p
  afterBoard : Riders p
  physicalStart : (a : Dir) → Train p a → Station p
  physicalEnd : (a : Dir) → Train p a → Station p
  terminalQueue : Scenario p → Dir → Station p → Station p → Class → ℝ

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def last (p : Parameter) : Station p := Fin.last (p.extraStations+1)
def departure {p : Parameter} (d : Input p) (x : Plan p) (a : Dir) (k : Train p a) (s : Station p) :=
  x.start a k + (∑ i, if i < s then d.run a i else 0) + ∑ i : Station p, if i.val ≠ 0 ∧ i ≤ s then d.stop a i else 0
def trainsNeeded {p : Parameter} (x : Plan p) : ℝ :=
  (∑ a, (p.trains a : ℝ)) - (∑ a, ∑ b, ∑ i, ∑ j, bit (x.turn a b i j))
def rail {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ a k, d.lowStart a k ≤ x.start a k ∧ x.start a k ≤ d.highStart a k) ∧
  (∀ a (i j : Train p a) s, i.val+1 = j.val → d.minHeadway ≤ departure d x a j s - departure d x a i s ∧
    departure d x a j s - departure d x a i s ≤ d.maxHeadway) ∧
  (∀ a k, (∑ b, ∑ j, bit (x.turn a b k j)) ≤ 1 ∧ (∑ b, ∑ j, bit (x.turn b a j k)) ≤ 1) ∧
  (∀ a b i j, x.turn a b i j = true →
    let e := if x.short a i then d.shortEnd a else last p
    let s := if x.short b j then d.shortStart b else 0
    let gap := departure d x b j s - (departure d x a i e - d.stop a e)
    a ≠ b ∧ x.short a i = x.short b j ∧ e.val+s.val = p.extraStations+1 ∧
      d.minTurn ≤ gap ∧ gap ≤ d.maxTurn) ∧ trainsNeeded x ≤ d.fleet

def prior {n : Nat} {α : Type} (s : Fin n → α) (z : α) (t : Fin n) : α :=
  if t.val = 0 then z else s ⟨t.val-1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
def beforeAlight {p : Parameter} (x : Decision p) (w : Scenario p) (a : Dir) (k : Train p a) (s j : Station p) :=
  prior (fun i => x.afterBoard w a k i j) 0 s
def transfers {p : Parameter} (d : Input p) (x : Decision p) (w : Scenario p) (a : Dir) (k : Train p a) (s j : Station p) : ℝ :=
  if x.short a k = true ∧ s = d.shortEnd a ∧ s < j then beforeAlight x w a k s j else 0
def continuing {p : Parameter} (d : Input p) (x : Decision p) (w : Scenario p) (a : Dir) (k : Train p a) (s j : Station p) : ℝ :=
  if s < j then beforeAlight x w a k s j - transfers d x w a k s j else 0
def ratio {p : Parameter} (d : Input p) (x : Decision p) (w : Scenario p) (a : Dir) (k : Train p a) (s : Station p) : ℝ :=
  (∑ j, continuing d x w a k s j)/d.capacity

-- Taylor's nonnegative partial sums determine exp(|x|) exactly.
def exponential (x : ℝ) : ℝ :=
  let e := sSup (Set.range fun k : Nat => ∑ n ∈ Finset.range k, |x|^n / (n.factorial : ℝ))
  if 0 ≤ x then e else e⁻¹

def share {p : Parameter} (d : Input p) (x : Decision p) (w : Scenario p) (a : Dir) (k : Train p a) (s : Station p) : ℝ :=
  if x.short a k = true ∧ d.shortStart a ≤ s ∧ s < d.shortEnd a then
    ∑ j : Train p a, if k < j ∧ x.short a j = false ∧ (∀ h, k < h → h < j → x.short a h = true) then
      d.transferScale / (1 + exponential (d.sensitivity*(ratio d x w a k s - ratio d x w a j s))) else 0
  else 0

def newDemand {p : Parameter} (d : Input p) (x : Plan p) (w : Scenario p) (a : Dir) (k : Train p a) (s j : Station p) : ℝ :=
  let lo := prior (fun h => departure d x a h s) 0 k
  let hi := departure d x a k s
  if s < j then ∑ v, d.rate w a s j v * max 0 (min hi (d.endPeriod v) - max lo (d.beginPeriod v)) else 0

def eligible {p : Parameter} (d : Input p) (x : Plan p) (a : Dir) (k : Train p a) (s : Station p) (c : Class) : Bool :=
  decide (x.short a k = false ∨ (d.shortStart a ≤ s ∧ s < d.shortEnd a ∧ c ≠ 1))
def demandAt {p : Parameter} (d : Input p) (x : Decision p) (w : Scenario p) (a : Dir) (k : Train p a) (s : Station p) : ℝ :=
  ∑ j, ∑ c, if eligible d x.toPlan a k s c then x.queue w a k s j c else 0
def boarding {p : Parameter} (x : Plan p) (w : Scenario p) (a : Dir) (k : Train p a) (s : Station p) : ℝ :=
  ∑ j, ∑ c, x.board w a k s j c

def passengerFlow {p : Parameter} (d : Input p) (x : Decision p) (w : Scenario p) (a : Dir) (k : Train p a) (s : Station p) : Prop :=
  (∀ j c, let arrivals := newDemand d x.toPlan w a k s j
          let fraction := share d x w a k s
          let direct := d.shortStart a ≤ s ∧ j ≤ d.shortEnd a
          let joined := if direct then (if c = 0 then arrivals else 0)
                        else if c = 1 then (1-fraction)*arrivals else if c = 2 then fraction*arrivals else 0
          let priorQueue := prior (fun h => x.queue w a h s j c - x.board w a h s j c) 0 k
          x.queue w a k s j c = priorQueue + joined + (if c = 1 then transfers d x w a k s j else 0) ∧
            0 ≤ x.board w a k s j c ∧ x.board w a k s j c ≤ x.queue w a k s j c ∧
            (eligible d x.toPlan a k s c = false → x.board w a k s j c = 0)) ∧
  (∀ j, x.afterBoard w a k s j = continuing d x w a k s j + ∑ c, x.board w a k s j c) ∧
  boarding x.toPlan w a k s = min (d.capacity - ∑ j, continuing d x w a k s j) (demandAt d x w a k s)

def score {p : Parameter} (d : Input p) (x : Decision p) (w : Scenario p) : ℝ :=
  let load := ∑ a, ∑ k, ∑ s : Station p, if s ≠ last p then
    let rate := (∑ j, x.afterBoard w a k s j)/d.capacity
    max 0 (rate-d.highLoad) + d.underuse*max 0 (d.lowLoad-rate) else 0
  let queue := ∑ a, ∑ k, ∑ s : Station p, if s ≠ last p then demandAt d x w a k s - boarding x.toPlan w a k s else 0
  (d.weight 0*load/d.scale 0 + d.weight 1*queue/d.scale 1 + d.weight 2*trainsNeeded x.toPlan/d.scale 2) / (∑ c, d.weight c)

def endpoints {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  ∀ a k, (x.physicalStart a k = if x.short a k = true ∧ (d.depot a (d.shortStart a) = true ∨
    ∃ b i, x.turn b a i k = true) then d.shortStart a else 0) ∧
    x.physicalEnd a k = if x.short a k = true ∧ (d.depot a (d.shortEnd a) = true ∨
    ∃ b j, x.turn a b k j = true) then d.shortEnd a else last p

def terminalDemand {p : Parameter} (d : Input p) (x : Decision p) (w : Scenario p) (a : Dir)
    (s j : Station p) (c : Class) : ℝ :=
  let lastTime := if h : 0 < p.trains a then
    departure d x.toPlan a ⟨p.trains a-1, Nat.sub_lt h Nat.zero_lt_one⟩ s else 0
  let unserved := if h : 0 < p.trains a then
    let k : Train p a := ⟨p.trains a-1, Nat.sub_lt h Nat.zero_lt_one⟩
    x.queue w a k s j c-x.board w a k s j c else 0
  let extra := ∑ n, d.rate w a s j n * max 0 (d.endPeriod n - max lastTime (d.beginPeriod n))
  let destinationClass : Class := if d.shortStart a ≤ s ∧ j ≤ d.shortEnd a then 0 else 1
  unserved + if s < j ∧ c = destinationClass then extra else 0

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => 0 < d.capacity ∧ (∀ a, d.shortStart a < d.shortEnd a) ∧ (∀ v, d.beginPeriod v < d.endPeriod v) ∧
    (∀ w, 0 ≤ d.probability w) ∧ (∑ w, d.probability w) = 1 ∧ (∀ c, d.scale c ≠ 0) ∧ (∑ c, d.weight c) ≠ 0
  feasible := fun d x => rail d x.toPlan ∧ endpoints d x ∧ (∀ w a k s, passengerFlow d x w a k s) ∧
    ∀ w a s j c, x.terminalQueue w a s j c = terminalDemand d x w a s j c ∧ 0 ≤ x.terminalQueue w a s j c
  observe := fun _ x => x.toPlan
  value := fun d x => ∑ w, d.probability w * score d x w
  sense := .min

end
end WholeReference
