import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace PhysicalFreight
open scoped BigOperators
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

structure Parameter where
  locations : Nat
  lastDay : Nat
  states : Nat
  outcomes : Nat
abbrev I (p : Parameter) := Fin p.locations
abbrev Day (p : Parameter) := Fin (p.lastDay+1)
abbrev S (p : Parameter) := Fin p.states
abbrev O (p : Parameter) := Fin p.outcomes
abbrev Cargo (p : Parameter) := I p → I p → Day p → Nat
abbrev Move (p : Parameter) := I p → I p → I p → Day p → Nat
abbrev Decision (p : Parameter) := S p → Move p
def next {p : Parameter} (t : Day p) : Day p := ⟨(t.val+1)%(p.lastDay+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
def age {p : Parameter} (t start : Day p) := (t.val+(p.lastDay+1)-start.val)%(p.lastDay+1)
structure Input (p : Parameter) where
  day : S p → Day p
  stock : S p → Cargo p
  start : S p
  capacity : Day p → I p → I p → Nat
  distance : I p → I p → ℝ -- length of a physical arc when one exists
  alt : I p → I p → I p × I p
  catalog : Day p → Finset (Move p) -- only non-holding movements are stored
  release : I p → Day p → Day p
  manifest : Day p → O p → Cargo p
  mass : Day p → O p → ℝ
  shortest : I p → I p → ℝ
  minDays : Day p → I p → I p → Nat
  threshold : Nat
  unitRevenue : ℝ
  lateCost : ℝ
  outCost : ℝ
  discount : ℝ
def paths {p : Parameter} (d : Input p) : Nat → Day p → I p → I p → Prop
  | 0,_,i,j => i=j
  | n+1,t,i,j => ∃ z, (i=z ∨ 0<d.capacity t i z) ∧ paths d n (next t) z j
def flatPath {p : Parameter} (d : Input p) : List (I p) → I p → I p → ℝ → Prop
  | [],i,j,c => i=j ∧ c=0
  | z::zs,i,j,c => (∃ t, 0<d.capacity t i z) ∧ flatPath d zs z j (c-d.distance i z)
def metricOK {p : Parameter} (d : Input p) :=
  (∀ t i j, paths d (d.minDays t i j) t i j ∧ ∀ n, paths d n t i j → d.minDays t i j ≤ n) ∧
  ∀ i j, (∃ zs, flatPath d zs i j (d.shortest i j)) ∧ ∀ zs c, flatPath d zs i j c → d.shortest i j ≤ c
def actionOK {p : Parameter} (d : Input p) (s : S p) (a : Move p) :=
  a ∈ d.catalog (d.day s) ∧ (∀ i j dest l, 0<a i j dest l → i ≠ dest ∧ i ≠ j ∧
    (j=(d.alt i dest).1 ∨ j=(d.alt i dest).2)) ∧
  (∀ i j, (∑ dest, ∑ l, a i j dest l) ≤ d.capacity (d.day s) i j) ∧
  ∀ i dest l, (∑ j, a i j dest l) ≤ d.stock s i dest l
def flow {p : Parameter} (d : Input p) (s : S p) (a : Move p) (i j dest : I p) (l : Day p) :=
  if i=j then d.stock s i dest l-∑ z, a i z dest l else a i j dest l
def late {p : Parameter} (d : Input p) (t : Day p) (dest : I p) (l : Day p) :=
  age t (d.release dest l) - age l (d.release dest l)
def outsourced {p : Parameter} (d : Input p) (t : Day p) (j dest : I p) (l : Day p) :=
  age l (d.release dest l) + d.threshold ≤ age t (d.release dest l)+d.minDays (next t) j dest
def carry {p : Parameter} (d : Input p) (s : S p) (a : Move p) (j dest : I p) (l : Day p) :=
  if j=dest ∨ outsourced d (d.day s) j dest l then 0 else ∑ i, flow d s a i j dest l
def successor {p : Parameter} (d : Input p) (s : S p) (a : Move p) (o : O p) (z : S p) :=
  d.day z=next (d.day s) ∧ ∀ i dest l,
    d.stock z i dest l=carry d s a i dest l+d.manifest (d.day z) o i dest l
def initial {p : Parameter} (d : Input p) (s : S p) := d.day s=0 ∧ ∃ o, d.stock s=d.manifest 0 o
def closed {p : Parameter} (d : Input p) : Prop :=
  initial d d.start ∧ Function.Injective (fun s => (d.day s,d.stock s)) ∧
  (∀ o, ∃ s, d.day s=0 ∧ d.stock s=d.manifest 0 o) ∧
  (∀ s a, actionOK d s a → (∀ o, ∃ z, successor d s a o z) ∧
    ∀ i dest l, 0<carry d s a i dest l → age (d.day s) (d.release dest l)+1 < p.lastDay+1) ∧
  ∀ s, ∃ root, initial d root ∧ Relation.ReflTransGen
    (fun z w => ∃ a o, actionOK d z a ∧ successor d z a o w) root s
def reward {p : Parameter} (d : Input p) (s : S p) (a : Move p) :=
  ∑ i, ∑ j, ∑ dest, ∑ l, (flow d s a i j dest l:ℝ)*
    (if j=dest then d.unitRevenue-d.lateCost*late d (d.day s) dest l
     else if outsourced d (d.day s) j dest l then -d.outCost*d.shortest j dest else 0)
structure Policy (p : Parameter) where
  choose : Decision p
  worth : S p → ℝ
def model (p : Parameter) : ModelJudge.Model (Input p) (Decision p) ℝ where
  Raw := fun _ => Policy p
  accepts := fun d => 0<d.discount ∧ d.discount<1 ∧ metricOK d ∧ closed d ∧
    (∀ t, (∑ o, d.mass t o)=1 ∧ (∀ o, 0<d.mass t o) ∧ (fun _ _ _ _ => 0) ∈ d.catalog t) ∧
    (∀ t i, d.capacity t i i=0) ∧
    (∀ t o i dest l, 0<d.manifest t o i dest l → i ≠ dest ∧ t=d.release dest l) ∧
    ∀ s i l, d.stock s i i l=0
  feasible := fun d x => ∀ s, actionOK d s (x.choose s) ∧
    x.worth s = reward d s (x.choose s)+d.discount*(∑ o, d.mass (next (d.day s)) o*
      ∑ z, if successor d s (x.choose s) o z then x.worth z else 0)
  observe := fun _ x => x.choose
  value := fun d x => x.worth d.start
  sense := .max
theorem noDestinationCarry {p : Parameter} (d : Input p) (s : S p) (a : Move p) (i : I p) (l : Day p) :
    carry d s a i i l=0 := by simp [carry]

end
end PhysicalFreight
