import ModelJudge
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Algebra.BigOperators.Fin

namespace LearningQueues
open scoped BigOperators
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology BigOperators
attribute [local instance] Classical.propDecidable
inductive Algorithm | ucb | vanishing deriving DecidableEq
structure Parameter where
  order : Nat
  extraActions : Nat
abbrev I (p : Parameter) := Fin p.order
abbrev A (p : Parameter) := Fin (p.extraActions+1)
abbrev Flow (p : Parameter) := I p → I p → ℝ
abbrev Log (p : Parameter) := I p → I p → List Bool
structure Input (p : Parameter) where
  algo : Algorithm
  arrival : I p → ℝ
  service : I p → ℝ
  epsilon : ℝ
  alpha : ℝ
  beta : ℝ
  hzero : ℝ
  trueMean : Flow p -- available only when generating a completed job's payoff or valuing its flow
  basic : A p → Flow p
  tie : Nat → Log p → Finset (A p) → A p
def validFlow {p : Parameter} (d : Input p) (margin : ℝ) (x : Flow p) :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, (∑ j, x i j)=d.arrival i) ∧ ∀ j, (∑ i, x i j) ≤ d.service j-margin
def vertex {p : Parameter} (d : Input p) (margin : ℝ) (x : Flow p) :=
  validFlow d margin x ∧ ∀ y z, validFlow d margin y → validFlow d margin z →
    (∀ i j, y i j+z i j=2*x i j) → y=z
def nondegenerate {p : Parameter} (d : Input p) (x : Flow p) (margin : ℝ) :=
  (Finset.univ.filter (fun ij : I p × I p => 0<x ij.1 ij.2)).card+
    (Finset.univ.filter (fun j : I p => (∑ i, x i j)<d.service j-margin)).card=2*p.order
def episodeLength {p : Parameter} (d : Input p) (k : Nat) :=
  d.alpha*(Real.log (2*p.order*k))^d.beta+d.hzero
def tuning {p : Parameter} (d : Input p) :=
  d.beta>1 ∧ 1≤d.alpha ∧ 1≤d.hzero ∧
  ∀ a, (∀ i j, 0<d.basic a i j → 4 ≤ d.hzero*d.basic a i j) ∧ ∀ j,
    let l := ∑ i, d.basic a i j
    let m := d.service j
    let r := l/m
    0<r ∧ r<1 ∧ (3*(l+m)*Real.log r-2*Real.sqrt ((m-l)^2+9*l*m*(Real.log r)^2))/
      (2*(m-l)^2*Real.log r) ≤ d.alpha
def rewardRate {p : Parameter} (d : Input p) (x : Flow p) :=
  ∑ i, ∑ j, d.trueMean i j*x i j
def sameBasis {p : Parameter} (d : Input p) (x₀ xε : Flow p) :=
  (∀ i j, 0<x₀ i j ↔ 0<xε i j) ∧
  (∀ j, (∑ i, x₀ i j)<d.service j ↔ (∑ i, xε i j)<d.service j-d.epsilon)
def dualOK {p : Parameter} (d : Input p) :=
  ∀ u v : I p → ℝ, (∀ j, 0≤v j) → (∀ i j, d.trueMean i j≤u i+v j) →
    (∀ u' v' : I p → ℝ, (∀ i j, u i+v j=d.trueMean i j → u' i+v' j=d.trueMean i j) →
      (∀ j, v j=0 → v' j=0) → u'=u ∧ v'=v) →
    (Finset.univ.filter (fun ij : I p × I p => u ij.1+v ij.2=d.trueMean ij.1 ij.2)).card+
      (Finset.univ.filter (fun j : I p => v j=0)).card=2*p.order
def dataOK {p : Parameter} (d : Input p) :=
  2 ≤ p.order ∧ p.order≤4 ∧ 0<d.epsilon ∧
  (∀ i, 0<d.arrival i ∧ d.epsilon < d.service i-d.arrival i) ∧
  (∀ i j, 0 ≤ d.trueMean i j ∧ d.trueMean i j ≤ 1) ∧
  (∀ i j k l, d.trueMean i j<d.trueMean k l → d.trueMean k l<1) ∧
  Function.Injective d.basic ∧ (∀ x, (∃ a, d.basic a=x) ↔ vertex d d.epsilon x) ∧
  (∀ a, nondegenerate d (d.basic a) d.epsilon) ∧
  (∃ x a, vertex d 0 x ∧ nondegenerate d x 0 ∧ sameBasis d x (d.basic a)) ∧ dualOK d ∧
  (∃ a, ∀ b, b≠a → rewardRate d (d.basic b)<rewardRate d (d.basic a)) ∧
  (∀ k l (s : Finset (A p)), s.Nonempty → d.tie k l s ∈ s) ∧ tuning d
def greatest {p : Parameter} (score : A p → ℝ) (available : Finset (A p)) :=
  available.filter fun a => ∀ b ∈ available, score b ≤ score a
def ones (l : List Bool) := (l.filter id).length
def ucb {p : Parameter} (d : Input p) (completed : Nat) (l : Log p) : A p :=
  let unseen := Finset.univ.filter fun a => ∃ i j, 0<d.basic a i j ∧ (l i j).isEmpty=true
  let score := fun a => ∑ i, ∑ j, if 0<d.basic a i j then
    d.basic a i j*((ones (l i j):ℝ)/(l i j).length+Real.sqrt (Real.log completed/(l i j).length)) else 0
  d.tie completed l (if completed=0 then Finset.univ else if unseen.Nonempty then unseen else greatest score Finset.univ)
def pick {p : Parameter} (d : Input p) (l : Log p) : A p :=
  let total := ∑ i, ∑ j, (l i j).length
  let m := Nat.findGreatest (fun n => ∀ i j, n^4 ≤ (l i j).length) total
  let score := fun a => ∑ i, ∑ j, d.basic a i j*(ones ((l i j).take (m^4)):ℝ)
  let ok := fun a => ∀ b, score b-(⌊∑ i, d.arrival i⌋₊:ℝ)*(m:ℝ)^3 ≤ score a
  if m=0 then 0 else ((List.finRange (p.extraActions+1)).find? fun a => decide (ok a)).getD 0
structure Queue (p : Parameter) where
  busy : I p → Option (I p)
  waiting : List (I p × I p) -- global original arrival order, (class,server)
  history : Log p
  action : A p
  epoch : Nat
  boundary : ℝ
def initial {p : Parameter} (d : Input p) : Queue p :=
  let l : Log p := fun _ _ => []
  ⟨fun _ => none,[],l,ucb d 0 l,1,episodeLength d 1⟩
def assign {p : Parameter} (q : Queue p) (i j : I p) : Queue p :=
  if (q.busy j).isNone then {q with busy := Function.update q.busy j (some i)}
  else {q with waiting := q.waiting++[(i,j)]}
def pop {p : Parameter} (j : I p) : List (I p × I p) → Option (I p) × List (I p × I p)
  | [] => (none,[])
  | v::vs => if v.2=j then (some v.1,vs) else let z := pop j vs; (z.1,v::z.2)
def doneJob {p : Parameter} (q : Queue p) (i j : I p) (reward : Bool) : Queue p :=
  let (now,waiting) := pop j q.waiting
  {q with
    busy := Function.update q.busy j now
    waiting := waiting
    history := Function.update q.history i (Function.update (q.history i) j (q.history i j ++ [reward]))}
def reroute {p : Parameter} (d : Input p) (a : A p) (f : Queue p → ℝ) :
    List (I p × I p) → Queue p → ℝ
  | [],q => f q
  | h::ts,q => ∑ j, (d.basic a h.1 j/d.arrival h.1)*reroute d a f ts (assign q h.1 j)
def advance {p : Parameter} (d : Input p) (untilTime : ℝ) (f : Queue p → ℝ) : Nat → Queue p → ℝ
  | 0,q => f q
  | n+1,q => if d.algo=.vanishing ∨ untilTime<q.boundary then f q else
    let a := ucb d q.epoch q.history
    let z := {q with action:=a,epoch:=q.epoch+1,boundary:=q.boundary+episodeLength d (q.epoch+1)}
    if a=q.action then advance d untilTime f n z
    else reroute d a (advance d untilTime f n) z.waiting {z with waiting:=[]}
def stationProb {p : Parameter} (d : Input p) (q : Queue p) (t : ℝ) (i j : I p) :=
  match d.algo with
  | .ucb => d.basic q.action i j/d.arrival i
  | .vanishing =>
    let g := 1/(1+t)
    g*(d.service j-d.epsilon)/(∑ k, (d.service k-d.epsilon))+(1-g)*d.basic (pick d q.history) i j/d.arrival i
def intensity {p : Parameter} (d : Input p) := (∑ i, d.arrival i)+(∑ j, d.service j)
def event {p : Parameter} (d : Input p) (t : ℝ) (f : Queue p → ℝ) (q : Queue p) :=
  ((∑ i, d.arrival i*(∑ j, stationProb d q t i j*f (assign q i j)))+
    (∑ j, d.service j*(match q.busy j with
      | none => f q -- unused potential service event
      | some i => d.trueMean i j*f (doneJob q i j true)+(1-d.trueMean i j)*f (doneJob q i j false))))/intensity d
-- Conditional on n+1 arrivals of the superposed Poisson event clock, the
-- fraction elapsed to its first event has density (n+1)(1-u)^n on [0,1].
def ordered {p : Parameter} (d : Input p) (f : Queue p → ℝ) : Nat → ℝ → ℝ → Queue p → ℝ
  | 0,_,_,q => f q
  | n+1,t,h,q => ∫ u in Set.Icc (0:ℝ) 1,
      ((n:ℝ)+1)*(1-u)^n*
        (let time := t+h*u
         advance d time (event d time (ordered d f n time (h*(1-u)))) (⌈time⌉₊+1) q)
def departures {p : Parameter} (d : Input p) (i j : I p) (t : ℝ) :=
  let rate := intensity d*t
  Real.exp (-rate) * ∑' n : Nat, rate^n/(n.factorial:ℝ)*
    ordered d (fun q => (q.history i j).length) n 0 t (initial d)
def admissible {p : Parameter} (d : Input p) :=
  (∀ i, ∃ v : ℝ, Tendsto (fun t : ℝ => t*d.arrival i-∑ j, departures d i j t) atTop (𝓝 v)) ∧
    ∀ j t, 0 ≤ t → (∑ i, departures d i j t) ≤ t*(d.service j-d.epsilon)
def model (p : Parameter) : ModelJudge.Model (Input p) (Flow p) ℝ where
  Raw := fun _ => Flow p
  accepts := dataOK
  feasible := fun d x => validFlow d d.epsilon x ∧
    (d.algo=.vanishing → ∀ θ : Flow p, (∀ i j, 0 ≤ θ i j ∧ θ i j ≤ 1) →
      admissible {d with trueMean:=θ}) ∧
    (∀ i j, Tendsto (fun t : ℝ => departures d i j t/t) atTop (𝓝 (x i j))) ∧
    ∀ y, validFlow d d.epsilon y → rewardRate d y ≤ rewardRate d x
  observe := fun _ x => x
  value := rewardRate
  sense := .max
theorem physicalLimitUnique {p : Parameter} {d : Input p} {x y : Flow p}
    (h : (model p).feasible d x) (k : (model p).feasible d y) : x=y := by
  funext i j
  exact tendsto_nhds_unique (h.2.2.1 i j) (k.2.2.1 i j)
theorem actualPayoffLimit {p : Parameter} {d : Input p} {x : Flow p}
    (h : (model p).feasible d x) :
    Tendsto (fun t : ℝ => ∑ i, ∑ j, d.trueMean i j*(departures d i j t/t))
      atTop (𝓝 ((model p).value d x)) := by
  apply tendsto_finset_sum
  intro i _
  apply tendsto_finset_sum
  intro j _
  exact (tendsto_const_nhds : Tendsto (fun _ : ℝ => d.trueMean i j) atTop _).mul (h.2.2.1 i j)

end
end LearningQueues
