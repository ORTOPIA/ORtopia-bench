import Proof
import Mathlib.Tactic
namespace Road31
noncomputable section
open WholeReference Road Finset Classical
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 6000000
attribute [local instance] Classical.propDecidable
variable {p : Parameter}

def stops (d : Input p) (r : Route p) : Stops p :=
  (.source,-d.service .source) :: (r.stops ++ [(.sink,r.returnTime)])
def labels (d : Input p) (r : Route p) := (stops d r).map Prod.fst

def shape (d : Input p) (r : Route p) :=
  (labels d r).Nodup ∧
  (∀ j, Site.pickup j ∈ labels d r ↔ Site.drop j ∈ labels d r) ∧
  r.stops.length = 2*(∑ j,if Site.pickup j ∈ labels d r then 1 else 0)
def ordered (d : Input p) (r : Route p) :=
  ∀ j, Site.pickup j ∈ labels d r → ∃ i k : Fin (stops d r).length,
    i < k ∧ ((stops d r).get i).1 = .pickup j ∧ ((stops d r).get k).1 = .drop j

def windows (d : Input p) (r : Route p) :=
  ∀ i, let z := (stops d r).get i
       d.early z.1 ≤ z.2 ∧ z.2 ≤ d.late z.1
def dist (d : Input p) (t : ℝ) :=
  d.speed 0*t + ∑ k : Fin 6,
    (d.speed k.succ - d.speed k.castSucc)*max 0 (t-d.changeTime k)
def consecutive (d : Input p) (r : Route p) :=
  ∀ i j : Fin (stops d r).length, j.val = i.val.succ →
    let a := (stops d r).get i
    let b := (stops d r).get j
    b.2 ≥ a.2 + d.service a.1 ∧ dist d b.2 - dist d (a.2 + d.service a.1) ≥ d.distance a.1 b.1

def delta (d : Input p) (v : Site p) :=
  ∑ i, if v = .pickup i then d.quantity i else if v = .drop i then -d.quantity i else 0
def load (d : Input p) (l : Stops p) (i : Fin l.length) :=
  ∑ j : Fin l.length, if j ≤ i then delta d (l.get j).1 else 0
def capacity (d : Input p) (r : Route p) :=
  ∀ i : Fin (stops d r).length,
    0 ≤ load d (stops d r) i ∧ load d (stops d r) i ≤ d.capacity ∧
    (((stops d r).get i).1 = .source ∨ ((stops d r).get i).1 = .sink → load d (stops d r) i = 0)

def base (d : Input p) (r : Route p) :=
  d.early .source ≤ -d.service .source ∧ -d.service .source ≤ d.late .source ∧
  Road.timing d r.returnTime .source 0 0 r.stops
def paired (r : Route p) :=
  ∀ j, Road.trace j r.stops = if j ∈ Road.assigned r then [true,false] else []
end
end Road31
