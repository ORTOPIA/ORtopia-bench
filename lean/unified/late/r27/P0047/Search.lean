import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
set_option autoImplicit false
namespace Cycles47
-- The two disjoint legs each have five nodes (start, passenger 1,
-- passenger 2, passenger 3, finish) and only these four allowable arcs:
-- start→1, 1→finish, 2→3, 3→2. Their travel times (including reverse
-- strengthening data) are zero, unit costs, windows [0,1], Q = 2, M = 20.
-- Each pickup and corresponding delivery have quantities 1,0,0 in order.
-- One vehicle. All 8 arcs selected. q is zero at the four boundary nodes.
noncomputable section
structure Arc where
  before : ℝ
  after : ℝ
  deltaLoad : ℝ
def edge (e : Arc) : Prop :=
  let x : ℝ := 1
  let big := 20*(1-x)
  let u : ℝ := 0
  let p : ℝ := 0
  let t : ℝ := 0
  let d : ℝ := 1
  -- time, load, both customer links and perceived-time propagation
  (x=0 ∨ x=1) ∧ 0 ≤ d ∧ 1 ≤ d ∧ 0 ≤ p ∧ u ≥ u+t-big ∧
  e.after + 0 = e.before + e.deltaLoad ∧ -big ≤ 0 ∧ 0 ≤ big ∧
  0 + 0 = u ∧ 0 + 0 = p ∧ p + 0 = u + (p-u) + t*d-t
def node (load : ℝ) : Prop :=
  let g : ℝ := 0
  let δ : ℝ := 1
  let Q : ℝ := 2
  let ρ : ℝ := 1/2
  let u : ℝ := 0
  -- Both strengthening sums have one term at a customer.
  0 ≤ load ∧ load ≤ Q ∧ 0 ≤ g ∧ g ≥ load-ρ*Q ∧ g ≤ load-ρ*Q+20*δ ∧
  g ≤ 20*(1-δ) ∧ (δ=0 ∨ δ=1) ∧ 1 = 1+1*g ∧ 0 ≤ u ∧ u ≤ 1 ∧
  u ≥ 0 + max 0 (0-0+0)*1 ∧ u ≤ 1 + max 0 (1-1+0)*1
-- x stores the selected arc variables, in the order above, separately by leg.
structure Leg where
  first : ℝ
  exit : ℝ
  next : ℝ
  back : ℝ
def degrees (x : Leg) :=
  x.first=1 ∧ x.exit=1 ∧ x.first=x.exit ∧ x.next=1 ∧ x.back=1 ∧
  x.back=x.next ∧ x.next=x.back ∧ 1*x.exit+0*x.next+0*x.back ≤ 2
def used : Leg := ⟨1,1,1,1⟩
def referenceWitness : Prop :=
  degrees used ∧ degrees used ∧
  -- Loads (0,1,0,0,1) and (1,0,0,0,0).
  node 0 ∧ node 1 ∧ edge ⟨0,1,1⟩ ∧ edge ⟨1,1,0⟩ ∧ edge ⟨1,0,-1⟩ ∧ edge ⟨0,0,0⟩ ∧
  -- transfer, links and ride are identical at each of the three requests.
  let η : ℝ := 0
  let θ : ℝ := 0
  let w : ℝ := 0
  let τ : ℝ := 0
  let z : ℝ := 0
  let r : ℝ := 0
  let U1 : ℝ := 0
  let U2 : ℝ := 0
  let U3 : ℝ := 0
  let U4 : ℝ := 0
  let P1 : ℝ := 0
  let P2 : ℝ := 0
  let P3 : ℝ := 0
  let ηt : ℝ := 0
  let θt : ℝ := 0
  let firstLoad : ℝ := 0
  let lastLoad : ℝ := 1
  let fee : ℝ := 8
  (η=0 ∨ η=1) ∧ (θ=0 ∨ θ=1) ∧ (ηt=0 ∨ ηt=1) ∧ (θt=0 ∨ θt=1) ∧
  0 ≤ w ∧ 0 ≤ z ∧ 0 ≤ τ ∧ 0 ≤ r ∧
  η-θ=1-1 ∧ η+θ ≤ 1 ∧ (3*η)/20 ≤ ηt ∧ ηt ≤ 3*η ∧ (3*θ)/20 ≤ θt ∧ θt ≤ 3*θ ∧
  τ=U2+1*ηt+1*(1*η+0*η+0*η) ∧ w ≥ τ ∧ U3=w+1*θt+1*(1*θ+0*θ+0*θ) ∧
  w ≥ z-20*(1-θ) ∧ z ≥ τ-20*(1-η) ∧
  U2-U1 ≤ 1 ∧ U4-U3 ≤ 1 ∧ P1=U1 ∧ P3=U3+(P2-U2) ∧
  firstLoad=0 ∧ lastLoad=1*used.exit+0*used.next+0*used.back ∧
  r=0-0 ∧ r ≤ 1 ∧ fee=2*(used.first+used.exit+used.next+used.back)
theorem feasible : referenceWitness := by
  norm_num [referenceWitness,degrees,used,node,edge]
def manuscriptNecessary (x : Leg) (p q : ℝ) :=
  degrees x ∧ q ≥ p+1-10*(1-x.next) ∧ p ≥ q+1-10*(1-x.back)
theorem impossible : ¬∃ (x : Leg) (p q : ℝ), manuscriptNecessary x p q := by
  rintro ⟨x,p,q,hd,h1,h2⟩
  obtain ⟨_,_,_,hn,hb,_⟩ := hd
  rw [hn] at h1
  rw [hb] at h2
  linarith
theorem separation : referenceWitness ∧ ¬∃ x p q, manuscriptNecessary x p q :=
  ⟨feasible,impossible⟩
#print axioms feasible
#print axioms impossible
#print axioms separation
end
end Cycles47