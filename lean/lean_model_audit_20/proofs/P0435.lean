namespace P0435
-- Vertex/color/edge lists enumerate fixed sets once; edge u,v is unoriented
-- and appears once. Counts are integers; fractions in (49)–(51) are
-- cross-multiplied only for positive denominators.
def b (p : Bool) : Int := if p then 1 else 0
def sumI {T : Type} (f : T → Int) : List T → Int
  | [] => 0
  | i :: is => f i + sumI f is

structure Graph (V Col : Type) where
  vertices : List V
  edges : List (V × V)
  neighbors : V → List V
  color : Col → List V
  -- Allows integer, real, or extended-infinite small-subset conventions.
  Level : Type
  connectivity : (V → Bool) → Level
  cutLevel : Int → Level
  leLevel : Level → Level → Prop

def cut {V} (w : V → Bool) (e : V × V) := w e.1 != w e.2
def inside {V} (w : V → Bool) (e : V × V) := w e.1 && w e.2

def sizeI {T} (l : List T) : Int := Int.ofNat l.length

-- Shared literal rows C1, C3, C4 counts, C5. Each has identical summands.
def global {V Col} (g : Graph V Col) (x y : V → Bool) (t : V × V → Bool) : Prop :=
  1 ≤ sumI (fun i => b (x i)) g.vertices ∧ 1 ≤ sumI (fun i => b (y i)) g.vertices ∧
  (∀ c, let l := g.color c
        0 < sizeI l → sumI (fun i => b (y i)) l ≤ sizeI l * sumI (fun i => b (x i)) l ∧
                       sumI (fun i => b (x i)) l ≤ 1) ∧
  sumI (fun e => b (t e)) g.edges = sizeI g.vertices - 2 ∧
  (∀ U : V → Bool, let l := g.vertices.filter U
                   0 < sizeI l → sumI (fun e => b (t e)) (g.edges.filter (inside U)) ≤ sizeI l - 1) ∧
  (∀ W : V → Bool, g.leLevel (g.connectivity W) (g.cutLevel (sizeI (g.edges.filter (cut W)))) →
      1 ≤ sumI (fun i => if W i then 1-b (x i) else b (x i)) g.vertices)

def localAdjacent {V Col} (g : Graph V Col) (x y : V → Bool) : Prop :=
  ∀ i, let l := g.neighbors i
       let n := sumI (fun j => b (x j)) l
       b (y i) ≤ n ∧ (0 < sizeI l → n ≤ sizeI l * (b (y i) + b (x i)))

def refEdge (i j t : Bool) : Prop := b i + b j - 2*b i*b j ≤ 1 - b t
def candEdge (i j t : Bool) : Prop := b t ≤ 1 - b i + b j ∧ b t ≤ 1 + b i - b j

theorem edge_conversion (i j t : Bool) : refEdge i j t ↔ candEdge i j t := by
  unfold refEdge candEdge
  cases i <;> cases j <;> cases t <;> decide

def reference {V Col} (g : Graph V Col) (x y : V → Bool) (t : V × V → Bool) : Prop :=
  global g x y t ∧ localAdjacent g x y ∧ (∀ i, b (y i) ≤ 1 - b (x i)) ∧
    ∀ e, e ∈ g.edges → refEdge (x e.1) (x e.2) (t e)
def candidate {V Col} (g : Graph V Col) (x y : V → Bool) (t : V × V → Bool) : Prop :=
  global g x y t ∧ localAdjacent g x y ∧ (∀ i, b (x i) + b (y i) ≤ 1) ∧
    ∀ e, e ∈ g.edges → candEdge (x e.1) (x e.2) (t e)

theorem disjoint_conversion (x y : Bool) : b y ≤ 1 - b x ↔ b x + b y ≤ 1 := by omega

def refValue {V Col} (g : Graph V Col) (x y : V → Bool) :=
  sumI (fun e => b (x e.1)*b (y e.2) + b (x e.2)*b (y e.1)) g.edges
def candValue {V Col} (g : Graph V Col) (x y : V → Bool) :=
  sumI (fun e => b (x e.1 && y e.2) + b (x e.2 && y e.1)) g.edges

theorem binary_product (a d : Bool) : b a * b d = b (a && d) := by
  cases a <;> cases d <;> decide

theorem model {V Col} (g : Graph V Col) (x y : V → Bool) (t : V × V → Bool) :
    (reference g x y t ↔ candidate g x y t) ∧ refValue g x y = candValue g x y := by
  simp only [reference, candidate, edge_conversion, disjoint_conversion, refValue, candValue,
    binary_product, iff_self, and_self]

-- Injected deletion: keeping only the first of C4's two edge inequalities.
theorem one_sided_edge_witness : b true ≤ 1 - b false + b true ∧ ¬ refEdge false true true := by unfold refEdge; decide
end P0435
