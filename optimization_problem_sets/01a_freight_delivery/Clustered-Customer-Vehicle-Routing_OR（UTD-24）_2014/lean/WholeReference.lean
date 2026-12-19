import ModelJudge
import ArchiveReference
import Mathlib.Data.Real.Basic

/- CluVRP2 rows (8)–(15). Vertex none is the depot; an edge joins distinct
   vertices and is listed once. A supplied within-cluster cost must be a
   shortest Hamilton path cost for its endpoints. -/
namespace WholeReference

structure Parameter where
  clients : Nat
  clusters : Nat

abbrev Vertex (p : Parameter) := Option (Fin p.clients)
abbrev Edge (p : Parameter) := Vertex p × Vertex p

private def ids : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (ids n).map Fin.succ

private def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | v :: rest => rest.map (fun u => (v,u)) ++ pairs rest

structure Input (p : Parameter) where
  cluster : Fin p.clients → Fin p.clusters
  demand : Fin p.clients → ℝ
  vehicles : Nat
  capacity : ℝ
  road : Vertex p → Vertex p → ℝ
  insideCost : Fin p.clients → Fin p.clients → ℝ

abbrev Plan (p : Parameter) := Edge p → ℝ
abbrev Value (_ : Parameter) := ℝ

private def edges (p : Parameter) : List (Edge p) :=
  pairs (none :: (ids p.clients).map some)

private def members {p : Parameter} (d : Input p) (c : Nat) :=
  (ids p.clients).filter (fun i => (d.cluster i).val == c)

private noncomputable def clusterDemand {p : Parameter} (d : Input p) (c : Nat) : ℝ :=
  P0048.total d.demand (members d c)

private noncomputable def ceilR (q : ℝ) : ℝ := by
  classical
  exact if h : ∃ k : Int, (k : ℝ) - 1 < q ∧ q ≤ (k : ℝ) then ((Classical.choose h : Int) : ℝ) else 0

private noncomputable def data {p : Parameter} (d : Input p) : P0048.Data (Vertex p) ℝ where
  cls := fun v => v.map (fun i => (d.cluster i).val)
  clusters := (ids p.clusters).map Fin.val
  edges := edges p
  singleton := fun c => (members d c).length == 1
  depot := none
  m := d.vehicles
  Q := d.capacity
  demand := clusterDemand d
  ceilR := ceilR
  road := fun e => d.road e.1 e.2
  path := fun e => match e with
    | (some i, some j) => d.insideCost i j
    | _ => 0

private noncomputable def lengthFrom {p : Parameter} (d : Input p) (i : Fin p.clients) :
    List (Fin p.clients) → ℝ
  | [] => 0
  | j :: rest => d.road (some i) (some j) + lengthFrom d j rest

private def visitsCluster {p : Parameter} (d : Input p) (i j : Fin p.clients)
    (rest : List (Fin p.clients)) : Prop :=
  (i :: rest).Nodup ∧ ∃ beforeEnd, rest = beforeEnd ++ [j] ∧
    ∀ k, k ∈ i :: rest ↔ d.cluster k = d.cluster i

private def legal {p : Parameter} (d : Input p) : Prop :=
  0 < d.capacity ∧ (∀ i, 0 < d.demand i) ∧
  (∀ c : Fin p.clusters, (∃ i, d.cluster i = c) ∧ clusterDemand d c.val ≤ d.capacity) ∧
  (∀ i j, i ≠ j → d.road i j = d.road j i) ∧
  ∀ i j, i ≠ j → d.cluster i = d.cluster j →
    ∃ path, visitsCluster d i j path ∧ lengthFrom d i path = d.insideCost i j ∧
      ∀ other, visitsCluster d i j other → d.insideCost i j ≤ lengthFrom d i other

noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := fun d x => P0048.rows (data d) (P0048.crosses (data d)) x
  observe := fun _ x e => if e ∈ edges p then x e else 0
  value := fun d x => P0048.refValue (data d) x
  sense := .min

end WholeReference
