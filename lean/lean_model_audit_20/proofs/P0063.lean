import AuditCore
namespace P0063
open Audit

structure Data (N H S : Type) (R : Type) where
  node : H → N                         -- candidate hubs are nodes
  distinctNodes : ∀ k l, node k = node l → k = l
  origin : N → R
  demand : N → N → R
  capacity : H → R
  upper : H → H → S → R
  fixed : H → R
  assignCost : N → H → R
  dist : H → H → R
  beta : H → H → S → R                 -- reference fixed-service coefficient
  alpha : H → H → S → R                -- reference per-unit flow coefficient

variable {n h s : Nat} {R : Type} [OfNat R 0] [OfNat R 1] [Add R] [Mul R] [Sub R] [LE R]
variable (d : Data (Fin n) (Fin h) (Fin s) R)
variable (x : Fin n → Fin h → Bool) (z : Fin h → Fin h → Fin s → Bool)
variable (q : Fin n → Fin h → Fin h → Fin s → R)

def candidate :=
  (∀ i, total h (fun k => (bit (x i k) : R)) = 1) ∧
  (∀ i k, (bit (x i k) : R) ≤ bit (x (d.node k) k)) ∧
  (∀ k, total n (fun i => d.origin i * bit (x i k)) ≤ d.capacity k * bit (x (d.node k) k)) ∧
  (∀ k l, k ≠ l → (bit (x (d.node k) k) : R) + bit (x (d.node l) l) - 1 ≤
    total s (fun t => bit (z k l t))) ∧
  (∀ i k, total h (fun l => total s (fun t => q i k l t)) = d.origin i * bit (x i k)) ∧
  (∀ i l, total h (fun k => total s (fun t => q i k l t)) =
    total n (fun j => d.demand i j * bit (x j l))) ∧
  (∀ k l t, k ≠ l → total n (fun i => q i k l t) ≤ d.upper k l t * bit (z k l t)) ∧
  (∀ i k l t, 0 ≤ q i k l t)

def reference :=
  (∀ i, total h (fun k => (bit (x i k) : R)) = 1) ∧
  (∀ i k, (bit (x i k) : R) ≤ bit (x (d.node k) k)) ∧
  (∀ k, total n (fun i => d.origin i * bit (x i k)) ≤ d.capacity k * bit (x (d.node k) k)) ∧
  (∀ k l, k ≠ l → total s (fun t => (bit (z k l t) : R)) ≥
    bit (x (d.node k) k) + bit (x (d.node l) l) - 1) ∧
  (∀ i k, total s (fun t => total h (fun l => q i k l t)) = d.origin i * bit (x i k)) ∧
  (∀ i k, total s (fun t => total h (fun l => q i l k t)) =
    total n (fun j => d.demand i j * bit (x j k))) ∧
  (∀ t k l, k ≠ l → total n (fun i => q i k l t) ≤ d.upper k l t * bit (z k l t)) ∧
  (∀ i k l t, q i k l t ≥ 0)

theorem feasible_iff (L : SumLaws R) : candidate d x z q ↔ reference d x z q := by
  constructor
  · rintro ⟨a,b,c,e,f,g,j,k⟩
    refine ⟨a,b,c,e,?_,?_,fun t u v => j u v t,k⟩
    · intro i u; rw [total_swap L]; exact f i u
    · intro i u; rw [total_swap L]; exact g i u
  · rintro ⟨a,b,c,e,f,g,j,k⟩
    refine ⟨a,b,c,e,?_,?_,fun u v t => j t u v,k⟩
    · intro i u; rw [total_swap L]; exact f i u
    · intro i u; rw [total_swap L]; exact g i u

-- Unchanged first two cost terms. All pairs, including the diagonal,
-- enter both service terms. No symmetry of distances or rates is assumed.
def baseCost :=
  total h (fun k => d.fixed k * bit (x (d.node k) k)) +
  total n (fun i => total h (fun k => d.assignCost i k * bit (x i k)))

def candidateCost :=
  baseCost d x +
  total h (fun k => total h (fun l => total s (fun t => d.dist k l * d.beta k l t * bit (z k l t)))) +
  total n (fun i => total h (fun k => total h (fun l => total s (fun t => d.dist k l * d.alpha k l t * q i k l t))))

def referenceCost :=
  baseCost d x +
  total s (fun t => total h (fun k => total h (fun l => d.dist k l * d.beta k l t * bit (z k l t)))) +
  total s (fun t => total h (fun k => total h (fun l => total n (fun i => d.dist k l * d.alpha k l t * q i k l t))))

theorem move_last_first (L : SumLaws R) {a b c : Nat} (v : Fin a → Fin b → Fin c → R) :
    total a (fun i => total b (fun j => total c (v i j))) =
    total c (fun k => total a (fun i => total b (fun j => v i j k))) := by
  calc
    _ = total a (fun i => total c (fun k => total b (fun j => v i j k))) :=
      congrArg (total a) (funext (fun i => total_swap L b c (v i)))
    _ = _ := total_swap L a c _

theorem min_cost_preserved (L : SumLaws R) : candidateCost d x z q = referenceCost d x z q := by
  unfold candidateCost referenceCost
  rw [move_last_first L (fun k l t => d.dist k l * d.beta k l t * bit (z k l t))]
  congr 1
  calc
    _ = total n (fun i => total s (fun t => total h (fun k => total h (fun l =>
            d.dist k l * d.alpha k l t * q i k l t)))) :=
      congrArg (total n) (funext (fun i => move_last_first L (fun k l t => d.dist k l * d.alpha k l t * q i k l t)))
    _ = _ := by
      rw [total_swap L n s]
      apply congrArg (total s); funext t
      exact (move_last_first L (fun k l i => d.dist k l * d.alpha k l t * q i k l t)).symm

-- Negative control: reversing an actual directed pair in C6 changes the row.
-- The forward and reverse service are both active, with capacities 5 and 10.
def cap (fromHub toHub : Bool) : Nat := if fromHub = false ∧ toHub = true then 5 else 10
theorem reversed_capacity : 8 ≤ cap true false ∧ ¬ 8 ≤ cap false true := by decide

-- End-to-end witness: 2 assigned nodes, 2 open hubs, one service in each
-- direction. All 8 units originate at 0 and are demanded at node 1.
private def network : Data (Fin 2) (Fin 2) (Fin 1) Int where
  node := id
  distinctNodes := fun _ _ h => h
  origin := fun i => if i = 0 then 8 else 0
  demand := fun i j => if i = 0 ∧ j = 1 then 8 else 0
  capacity := fun _ => 8
  upper := fun k l _ => if k = 0 ∧ l = 1 then 5 else 10
  fixed := fun _ => 0
  assignCost := fun _ _ => 0
  dist := fun _ _ => 1
  beta := fun _ _ _ => 0
  alpha := fun _ _ _ => 0
private def transposed := {network with upper := fun k l t => network.upper l k t}
private def allocated (i k : Fin 2) := decide (i=k)
private def running (k l : Fin 2) (_ : Fin 1) := decide (k≠l)
private def loads (i k l : Fin 2) (_ : Fin 1) : Int :=
  if i=0 ∧ k=0 ∧ l=1 then 8 else 0

theorem reversed_capacity_whole_example :
    candidate transposed allocated running loads ∧ ¬ reference network allocated running loads := by
  unfold candidate reference
  decide
end P0063
