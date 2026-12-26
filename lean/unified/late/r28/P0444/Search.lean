import Mathlib.Data.Real.Irrational
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- P0444. Reference 9-15,25-45,65-93; original law, allocation, transition,
act, reward, expected. This witness needs no unreachable initial inventory.
One vehicle, one type, one customer class, A,B, two periods, all trips take
one period. Start at A in period 1 (a trip A->A at time 0 suffices).
First demand A->A is one. Second demand B->A is a Bernoulli variable.
The first observation is constant, hence independent of the second.
No other demand. Empty trips cost zero. Loaded A->A at date 1 pays theta,
B->A at date 2 pays one. All other coefficients are zero.
With one vehicle there is exactly one occupied origin in each period.
Its other origin row is forced to zero by nonnegativity and row balance.
Each choice below lists the four quantities from that occupied origin.
The arrived quantity at B is eB+lB, since all travel times equal one.
There is no terminal charge. -/
namespace R28Fleet
noncomputable section
def theta : ℝ := Real.sqrt 2 / 2

theorem probability :
    0 < theta ∧ theta < 1 ∧ ∀ q : ℚ, theta ≠ (q:ℝ) := by
  have hp := Real.sqrt_pos.2 (show (0:ℝ)<2 by norm_num)
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  unfold theta
  refine ⟨by linarith,by nlinarith,?_⟩
  intro q eq
  apply irrational_sqrt_two.ne_rat (2*q)
  push_cast
  linarith

structure Row where
  eA : ℕ
  eB : ℕ
  lA : ℕ
  lB : ℕ

def toB (r : Row) := r.eB + r.lB
def ok (r : Row) (d : ℕ) :=
  r.eA+r.lA+toB r=1 ∧ r.lA≤d ∧ r.lB=0
structure Plan where
  first : Row
  low : Row
  high : Row
-- Exactly the three observation histories, with no anticipative first choice.
def feasible (p : Plan) :=
  ok p.first 1 ∧ ok p.low 0 ∧ ok p.high (toB p.first)
def bank : Plan := ⟨⟨0,0,1,0⟩,⟨1,0,0,0⟩,⟨1,0,0,0⟩⟩
def move : Plan := ⟨⟨0,1,0,0⟩,⟨1,0,0,0⟩,⟨0,0,1,0⟩⟩

theorem honestInitial : ∃ i : ℕ, i ≤ 0 ∧ i + 1 = 1 := ⟨0,by decide,by decide⟩
theorem admissible : feasible bank ∧ feasible move := by
  norm_num [feasible,ok,toB,bank,move]

def reward (w : ℝ) (p : Plan) : ℝ :=
  (1-w)*(theta*p.first.lA+p.low.lA)+w*(theta*p.first.lA+p.high.lA)
def optimum (w : ℝ) (p : Plan) :=
  feasible p ∧ ∀ u, feasible u → reward w u ≤ reward w p

theorem values (w : ℝ) : reward w bank = theta ∧ reward w move = w := by
  constructor <;> simp [reward,bank,move] <;> ring

theorem noOtherImprovement (p : Plan) (h : feasible p) : reward theta p ≤ theta := by
  obtain ⟨⟨a,_,_⟩,⟨_,b,_⟩,⟨_,c,_⟩⟩ := h
  have z : p.low.lA = 0 := by omega
  have card : p.first.lA + p.high.lA ≤ 1 := by omega
  have bound : (p.first.lA:ℝ) + (p.high.lA:ℝ) ≤ 1 := by exact_mod_cast card
  have r := mul_le_mul_of_nonneg_left bound probability.1.le
  unfold reward
  rw [z,Nat.cast_zero]
  nlinarith

theorem bothBest : optimum theta bank ∧ optimum theta move := by
  refine ⟨⟨admissible.1,?_⟩,⟨admissible.2,?_⟩⟩
  · intro p hp
    rw [(values theta).1]
    exact noOtherImprovement p hp
  · intro p hp
    rw [(values theta).2]
    exact noOtherImprovement p hp

-- For any finite list of rational trajectory weights, even allowing a
-- redundant refinement of the two trajectories, the event weight is rational.
def mass : List ℚ → ℝ
  | [] => 0
  | w::l => (w:ℝ) + mass l
theorem massCast (l : List ℚ) : mass l = (l.sum:ℝ) := by
  induction l with
  | nil => simp [mass]
  | cons x l h => simp [mass,h]

theorem exactTie (w : ℝ) : (optimum w bank ∧ optimum w move) ↔ w = theta := by
  constructor
  · rintro ⟨a,b⟩
    have l := a.2 move admissible.2
    have r := b.2 bank admissible.1
    rw [(values w).1, (values w).2] at l r
    exact le_antisymm l r
  · rintro rfl
    exact bothBest

theorem lostOptimalDecision :
    optimum theta bank ∧ optimum theta move ∧
    ∀ l : List ℚ, ¬ (optimum (mass l) bank ∧ optimum (mass l) move) := by
  refine ⟨bothBest.1,bothBest.2,?_⟩
  intro l h
  have eq := (exactTie _).mp h
  rw [massCast] at eq
  exact probability.2.2 l.sum eq.symm
end
end R28Fleet
#print axioms R28Fleet.probability
#print axioms R28Fleet.honestInitial
#print axioms R28Fleet.admissible
#print axioms R28Fleet.noOtherImprovement
#print axioms R28Fleet.massCast
#print axioms R28Fleet.exactTie
#print axioms R28Fleet.lostOptimalDecision
