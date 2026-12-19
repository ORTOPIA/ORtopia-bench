namespace P0048
-- For a valid CluVRP2 input, cls = none exactly at the single depot;
-- edges is the complete list of unordered distinct pairs, each listed once.
-- R can be ℝ, with ceilR the usual ceiling valued in R.
variable {V R : Type} [DecidableEq V] [OfNat R 0] [OfNat R 1] [OfNat R 2]
  [Add R] [Mul R] [Div R] [LE R]
structure Data (V R : Type) where
  cls : V → Option Nat
  clusters : List Nat
  edges : List (V × V)
  singleton : Nat → Bool
  depot : V
  m : R
  Q : R
  demand : Nat → R
  ceilR : R → R
  road : V × V → R
  path : V × V → R
def total {A} [OfNat R 0] [Add R] (f : A → R) : List A → R
  | [] => 0
  | i :: is => f i + total f is
def inSet (s : Nat → Bool) : Option Nat → Bool
  | none => false
  | some h => s h
def ext (g : Data V R) (e : V × V) := g.cls e.1 != g.cls e.2
def crosses (g : Data V R) (s : Nat → Bool) (e : V × V) :=
  inSet s (g.cls e.1) != inSet s (g.cls e.2)
def cutOutside (g : Data V R) (s : Nat → Bool) (e : V × V) := ext g e && crosses g s e
theorem cut_filter (g : Data V R) (s : Nat → Bool) (e : V × V) :
    cutOutside g s e = crosses g s e := by
  by_cases eq : g.cls e.1 = g.cls e.2 <;> simp [cutOutside, ext, crosses, eq]
def one (h : Nat) (j : Nat) := j == h
def incident (i : V) (e : V × V) := i == e.1 || i == e.2
def dbl (g : Data V R) (e : V × V) :=
  (e.1 == g.depot && inSet g.singleton (g.cls e.2)) ||
  (e.2 == g.depot && inSet g.singleton (g.cls e.1))

def rows (g : Data V R) (cut : (Nat → Bool) → V × V → Bool) (x : V × V → R) : Prop :=
  (∀ e, e ∈ g.edges → if ext g e then
      if dbl g e then x e = 0 ∨ x e = 1 ∨ x e = 2 else x e = 0 ∨ x e = 1
      else 0 ≤ x e) ∧
  (∀ i h, g.cls i = some h → g.singleton h = false →
    total x (g.edges.filter (fun e => incident i e && (g.cls e.1 == some h) && (g.cls e.2 == some h))) =
    total x (g.edges.filter (fun e => incident i e && cut (one h) e))) ∧
  (∀ h, h ∈ g.clusters → total x (g.edges.filter (cut (one h))) = 2) ∧
  total x (g.edges.filter (incident g.depot)) = 2 * g.m ∧
  (∀ s : Nat → Bool, (∃ h, h ∈ g.clusters ∧ s h = true) →
    2 * g.ceilR (total g.demand (g.clusters.filter s) / g.Q) ≤ total x (g.edges.filter (cut s)))

def refValue (g : Data V R) (x : V × V → R) :=
  total (fun e => (if ext g e then g.road e else g.path e) * x e) g.edges
def candValue (g : Data V R) (x : V × V → R) :=
  total (fun e => if ext g e then g.road e * x e else g.path e * x e) g.edges

-- Equations (8)–(15) vs C1–C4, OBJ; projection is the identity on the
-- recorded edges. The precomputed Hamilton path and its cost are fixed data.
theorem model (g : Data V R) (x : V × V → R) :
  (rows g (crosses g) x ↔ rows g (cutOutside g) x) ∧ refValue g x = candValue g x := by
  have hc : cutOutside g = crosses g := funext (fun s => funext (cut_filter g s))
  have hv : (fun e => (if ext g e then g.road e else g.path e) * x e) =
      (fun e => if ext g e then g.road e * x e else g.path e * x e) := by
    funext e
    cases h : ext g e <;> simp [h]
  simp [hc, refValue, candValue, hv]

-- Injected singleton-only cut check: two unit-demand singleton clusters,
-- Q=1; singletons have degree 2 in the cycle 0-a-b-0 but joint cut is only 2.
theorem singletons_do_not_imply_union :
  (1+1 : Nat) ≥ 2*1 ∧ (1+1 : Nat) ≥ 2*1 ∧ ¬ ((1+1 : Nat) ≥ 2*2) := by decide
end P0048
