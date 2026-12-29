import ModelJudge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

inductive Task | optimize | evaluateLearning deriving DecidableEq
structure Parameter where
  outcomes : Nat
  leadPred : Nat
  grid : Nat -- horizon is grid squared
abbrev O (p : Parameter) := Fin p.outcomes
abbrev K (p : Parameter) := Fin (p.grid+1)
abbrev lead (p : Parameter) := p.leadPred+1
def horizon (p : Parameter) := p.grid^2
abbrev Pipeline (p : Parameter) := Fin (lead p) → ℝ
structure Observation (p : Parameter) where
  opening : ℝ
  pipeline : Pipeline p
  receipt : ℝ
abbrev Plan (p : Parameter) := List (Observation p) → ℝ
abbrev Value (_ : Parameter) := ℝ × ℝ -- cumulative cost and constant-order regret
/-- The known supply rule is fixed before any orders (source Section 3.2).
The old data field capacity holds the draw Z for all four alternatives. -/
inductive SupplyRule where
  | randomYield
  | capacity
  | saturation (alpha rho : ℝ)
  | proportional (k : ℝ)

namespace SupplyRule
def valid : SupplyRule → Prop
  | .randomYield | .capacity => True
  | .saturation a r => 0 < a ∧ r ≤ 1
  | .proportional k => 0 < k

/-- Arithmetic guards for evaluated quantities, not a convention for 0/0. -/
def definedAt (s : SupplyRule) (q z : ℝ) : Prop :=
  0 ≤ z ∧ match s with
  | .randomYield | .capacity => True
  | .saturation a r => (0 < z ∨ 0 < r) ∧ q + a * z ^ r ≠ 0
  | .proportional _ => q + z ≠ 0

def delivery (s : SupplyRule) (q z : ℝ) : ℝ :=
  match s with
  | .randomYield => q*z
  | .capacity => min q z
  | .saturation a r => q*z / (q + a * z ^ r)
  | .proportional k => q*k / (q + z)

/-- Source Observation 1 recovers the smaller delivery, not necessarily Z.
Only the observed order M and shipment y are used. Never access the hidden draw
or its probability law. The learned quantity is used only for active a ≤ M. -/
def compatible (s : SupplyRule) (M y a z : ℝ) : Prop :=
  s.definedAt M z ∧ s.definedAt a z ∧ s.delivery M z = y

def inferDelivery (s : SupplyRule) (M y a : ℝ) : ℝ :=
  if h : ∃ z, s.compatible M y a z then s.delivery a (Classical.choose h) else 0

theorem infer_of_identified (s : SupplyRule) (M y a z : ℝ)
    (actual : s.compatible M y a z)
    (identified : ∀ w, s.compatible M y a w → s.delivery a w = s.delivery a z) :
    s.inferDelivery M y a = s.delivery a z := by
  have ex : ∃ w, s.compatible M y a w := ⟨z, actual⟩
  rw [inferDelivery, dif_pos ex]
  exact identified _ (Classical.choose_spec ex)
end SupplyRule

structure Input (p : Parameter) where
  supply : SupplyRule := .capacity
  task : Task
  demand : O p → ℝ
  capacity : O p → ℝ
  mass : O p → ℝ
  upper : ℝ
  holding : ℝ
  lost : ℝ
  epochConstant : ℝ
  burn : Nat
  epochLength : Nat → Nat -- exact integer witnesses of the printed real lengths
def shift {p : Parameter} (x : Pipeline p) (newOrder : ℝ) (k : Fin (lead p)) :=
  if h : k.val+1 < lead p then x ⟨k.val+1,h⟩ else newOrder
def physical {p : Parameter} (d : Input p) (policy : Plan p) :
    Nat → List (Observation p) → ℝ → Pipeline p → ℝ
  | 0,_,_,_ => 0
  | n+1,h,stock,pipe => ∑ o, d.mass o*(
      let receipt := d.supply.delivery (pipe 0) (d.capacity o)
      let newHistory := h++[⟨stock,pipe,receipt⟩]
      let balance := stock+receipt-d.demand o
      d.holding*max 0 balance+d.lost*max 0 (-balance)+
        physical d policy n newHistory (max 0 balance) (shift pipe (policy newHistory)))
def cost {p : Parameter} (d : Input p) (policy : Plan p) (n : Nat) := physical d policy n [] 0 (fun _ => 0)
def trace {p : Parameter} (d : Input p) (a : Plan p) :
    List (O p) → List (Observation p) → ℝ → Pipeline p → List (Observation p)
  | [],h,_,_ => h
  | o::os,h,stock,pipe =>
    let receipt := d.supply.delivery (pipe 0) (d.capacity o)
    let h' := h++[⟨stock,pipe,receipt⟩]
    trace d a os h' (max 0 (stock+receipt-d.demand o)) (shift pipe (a h'))
def average {p : Parameter} (d : Input p) (q : ℝ) :=
  sInf (Set.range fun n : Nat => sSup (Set.range fun k : Nat => cost d (fun _ => q) (n+k+1)/((n+k+1:Nat):ℝ)))
def benchmark {p : Parameter} (d : Input p) :=
  sInf {v : ℝ | ∃ q : ℝ, q ≤ d.upper ∧ (∀ o, d.supply.definedAt q (d.capacity o)) ∧ v=average d q}
def quantity {p : Parameter} (d : Input p) (k : K p) := (k.val:ℝ)*d.upper/(p.grid:ℝ)
structure Learner (p : Parameter) where
  epoch : Nat
  age : Nat
  active : Finset (K p)
  simulated : K p → ℝ
  accumulated : K p → ℝ
def first (p : Parameter) : Learner p := ⟨1,0,Finset.univ,fun _ => 0,fun _ => 0⟩
def largest {p : Parameter} (d : Input p) (l : Learner p) := sSup ((quantity d) '' (l.active : Set (K p)))
def learn {p : Parameter} (d : Input p) (l : Learner p) (obs : Observation p) (endStock : ℝ) : Learner p :=
  let simulated := fun k => if l.age=lead p then obs.opening else l.simulated k
  let inferred := fun k => d.supply.inferDelivery (obs.pipeline 0) obs.receipt (quantity d k)
  let carried := fun k => if l.age < lead p then 0 else if 0 < endStock
    then max 0 (simulated k+inferred k+endStock-obs.opening-obs.receipt) else 0
  let acc := fun k => l.accumulated k + if d.burn ≤ l.age then d.holding*simulated k-d.lost*inferred k else 0
  if l.age+1 = d.epochLength l.epoch then
    let score := fun k => acc k/((d.epochLength l.epoch:ℝ)-d.burn)
    let best := sInf (score '' (l.active : Set (K p)))
    let keep := l.active.filter fun k => score k ≤ best+(d.holding+d.lost)/(2:ℝ)^(l.epoch+1)
    ⟨l.epoch+1,0,keep,fun _ => 0,fun _ => 0⟩
  else ⟨l.epoch,l.age+1,l.active,carried,acc⟩
def implements {p : Parameter} (d : Input p) (policy : Plan p) :
    Nat → List (Observation p) → ℝ → Pipeline p → Learner p → Prop
  | 0,_,_,_,_ => True
  | n+1,h,stock,pipe,l => ∀ o,
    let receipt := d.supply.delivery (pipe 0) (d.capacity o)
    let obs : Observation p := ⟨stock,pipe,receipt⟩
    let newHistory := h++[obs]
    let ending := max 0 (stock+receipt-d.demand o)
    policy newHistory = largest d l ∧
      implements d policy n newHistory ending (shift pipe (policy newHistory)) (learn d l obs ending)
def clockOK {p : Parameter} (d : Input p) :=
  0 < d.epochConstant ∧ lead p ≤ d.burn ∧
  (d.burn:ℝ)=d.epochConstant*max (Real.log (horizon p)) (2*(lead p:ℝ)) ∧
  ∀ n : Nat, 1 ≤ n → d.burn < d.epochLength n ∧
    (d.epochLength n:ℝ)=d.epochConstant*max ((4:ℝ)^(n+1)*Real.log (horizon p)) (3*(lead p:ℝ))
/-- Only actual arrivals on generated histories require a defined expression. -/
def pathDefined {p : Parameter} (d : Input p) (a : Plan p) :
    Nat → List (Observation p) → ℝ → Pipeline p → Prop
  | 0,_,_,_ => True
  | n+1,h,stock,pipe => ∀ o,
    d.supply.definedAt (pipe 0) (d.capacity o) ∧
    let receipt := d.supply.delivery (pipe 0) (d.capacity o)
    let h' := h ++ [⟨stock,pipe,receipt⟩]
    pathDefined d a n h' (max 0 (stock+receipt-d.demand o)) (shift pipe (a h'))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  -- Keep the finite outcome law and horizon of the released numerical model.
  accepts := fun d => d.supply.valid ∧
    (∀ o, d.supply.definedAt 0 (d.capacity o) ∧ d.supply.definedAt d.upper (d.capacity o)) ∧
    (d.task=.evaluateLearning → ∀ k o, d.supply.definedAt (quantity d k) (d.capacity o)) ∧
    0<p.grid ∧ 0 ≤ d.upper ∧ 0 ≤ d.holding ∧ 0 ≤ d.lost ∧
    (∀ o, 0 ≤ d.demand o ∧ 0 ≤ d.capacity o ∧ 0 < d.mass o) ∧ (∑ o, d.mass o)=1 ∧
    (∑ o, d.mass o*d.supply.delivery d.upper (d.capacity o)) < (∑ o, d.mass o*d.demand o) ∧
    (d.task=.evaluateLearning → clockOK d)
  feasible := fun d a => pathDefined d a (horizon p) [] 0 (fun _ => 0) ∧
    (d.task=.evaluateLearning → implements d a (horizon p) [] 0 (fun _ => 0) (first p))
  observe := fun d a h => if ∃ os : List (O p), 0<os.length ∧ os.length ≤ horizon p ∧
      h=trace d a os [] 0 (fun _ => 0) then a h else 0
  value := fun d a => let v := cost d a (horizon p)
                      (v,v-(horizon p:ℝ)*benchmark d)
  sense := .min

end
end WholeReference
