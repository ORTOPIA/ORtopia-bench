import ModelJudge
import ArchiveReference
import Mathlib.Data.Real.Basic

/- The graph and color partition are explicit. Each undirected edge is stored
   once, with the smaller endpoint first. For nontrivial induced subgraphs the
   supplied connectivity equals a minimum cut size; the small-set convention
   is a parameter of the instance. -/
namespace WholeReference

structure Parameter where
  vertices : Nat
  colors : Nat

inductive Level where
  | bottom
  | finite (v : ℝ)
  | top

private def vertices : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (vertices n).map Fin.succ

abbrev Vertex (p : Parameter) := Fin p.vertices
abbrev Edge (p : Parameter) := Vertex p × Vertex p

structure Input (p : Parameter) where
  edges : List (Edge p)
  color : Vertex p → Fin p.colors
  connectivity : (Vertex p → Bool) → Level

structure Plan (p : Parameter) where
  selected : Vertex p → Bool
  boundary : Vertex p → Bool
  retained : Edge p → Bool

abbrev Value (_ : Parameter) := Int

private def adjacent {p : Parameter} (d : Input p) (a b : Vertex p) : Bool :=
  decide ((a,b) ∈ d.edges ∨ (b,a) ∈ d.edges)

private noncomputable def graph {p : Parameter} (d : Input p) :
    P0435.Graph (Vertex p) (Fin p.colors) where
  vertices := vertices p.vertices
  edges := d.edges
  neighbors := fun v => (vertices p.vertices).filter (adjacent d v)
  color := fun c => (vertices p.vertices).filter (fun v => decide (d.color v = c))
  Level := Level
  connectivity := d.connectivity
  cutLevel := fun k => .finite (k : ℝ)
  leLevel := fun x y => match x, y with
    | .bottom, _ => True
    | _, .top => True
    | .finite u, .finite v => u ≤ v
    | _, _ => False

private def splits {p : Parameter} (w side : Vertex p → Bool) : Prop :=
  (∃ i, w i = true ∧ side i = true) ∧ (∃ j, w j = true ∧ side j = false)

private def cutSize {p : Parameter} (d : Input p) (w side : Vertex p → Bool) : Nat :=
  (d.edges.filter (fun e => w e.1 && w e.2 && (side e.1 != side e.2))).length

private def legal {p : Parameter} (d : Input p) : Prop :=
  d.edges.Nodup ∧ (∀ e ∈ d.edges, e.1 < e.2) ∧
  ∀ w, (∃ i j, i ≠ j ∧ w i = true ∧ w j = true) →
    ∃ s, splits w s ∧ d.connectivity w = .finite (cutSize d w s : ℝ) ∧
      ∀ t, splits w t → cutSize d w s ≤ cutSize d w t

noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := fun d x => P0435.reference (graph d) x.selected x.boundary x.retained
  observe := fun d x => {x with retained := fun e => decide (e ∈ d.edges) && x.retained e}
  value := fun d x => P0435.refValue (graph d) x.selected x.boundary
  sense := .max

end WholeReference
