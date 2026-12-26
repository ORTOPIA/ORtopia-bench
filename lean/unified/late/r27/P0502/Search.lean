import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option autoImplicit false
noncomputable section
namespace Bus502
-- One operating and one standby bus. L=4, H=2, Δ=2, E=1, A=B=0,
-- λ=σ=0, no passengers, zero initial delay. Continuously interpolate y(t)=t.
-- An empty outgoing bus has zero speed by (11); (14) still assigns duration 2.
def z (t : ℕ) : ℝ := if t = 0 then 1 else 0
def r (t : ℕ) : ℝ := if t = 2 then 2 else if t = 3 then 1 else 0
def u (t : ℕ) : ℝ := if r t = 0 then 1 else 0
def b (t : ℕ) : ℝ := if t ≤ 3 ∨ t % 2 = 1 then 2 else 0
def y (t : ℕ) : ℝ := t
def bit (x : ℝ) := x = 0 ∨ x = 1
def eligible (t : ℕ) :=
  bit (z t) ∧ bit (u t) ∧ z t ≤ 1 ∧ z t ≤ u t ∧
  -u t < r t ∧ r t ≤ (r t + 2)*(1-u t)
def reserve (t : ℕ) :=
  r (t+2) = (1-z t)*max (r t-2) 0 + z t*2 ∧ b (t+2) = z t*y (t+2)
def inside (t : ℕ) :=
  r (t+1) = max (r t-1) 0 ∧ b (t+1) = 2
theorem allChoices (t : ℕ) : eligible t := by
  by_cases h : t = 0
  · subst t; norm_num [eligible,bit,z,r,u]
  by_cases h2 : t = 2
  · subst t; norm_num [eligible,bit,z,r,u]
  by_cases h3 : t = 3
  · subst t; norm_num [eligible,bit,z,r,u]
  norm_num [eligible,bit,z,u,r,h,h2,h3]
theorem everyEpoch (n : ℕ) : reserve (2*n) ∧ inside (2*n) ∧ z (2*n+1) = 0 := by
  by_cases a : n=0
  · subst n; norm_num [reserve,inside,b,r,y,z]
  by_cases c : n=1
  · subst n; norm_num [reserve,inside,b,r,y,z]
  have h : 4 ≤ 2*n := by omega
  norm_num [reserve,inside,b,r,y,z,show 2*n ≠ 0 by omega,show 2*n ≠ 2 by omega,
    show 2*n ≠ 3 by omega,show 2*n+2 ≠ 2 by omega,show 2*n+2 ≠ 3 by omega,
    show 2*n+1 ≠ 2 by omega,show 2*n+1 ≠ 3 by omega,show ¬ 2*n+2 ≤ 3 by omega,
    show ¬ 2*n+1 ≤ 3 by omega,show (2*n+1) % 2 = 1 by omega,show (2*n+2) % 2 ≠ 1 by omega] <;> omega
-- The actual path in the manuscript is separate from the epoch variable.
-- The only retirement starts at 2. The position stays 2, occupancy and
-- commercial speed are zero; all remaining-distance denominators are 2.
def retired (t : ℕ) : ℝ := 2
def residual (t : ℕ) : ℝ := max (4-(t:ℝ)) 0
theorem operation (t : ℕ) :
    y (t+1) = y t + 1 ∧ (z t = 1 → b t = y (t+2)) ∧
    (2 ≤ t → retired (t+1) = retired t + 0 ∧
      (2+retired 2-retired t) = 2 ∧ residual (t+1) = max (residual t-1) 0) := by
  refine ⟨by simp [y],?_,?_⟩
  · intro hz
    by_cases he : t=0
    · subst t; norm_num [b,y]
    · norm_num [z,he] at hz
  · intro ht
    refine ⟨by simp [retired],by norm_num [retired],?_⟩
    simp only [residual,Nat.cast_add,Nat.cast_one]
    rcases le_total (t:ℝ) 4 with h|h
    · rw [max_eq_left (by linarith : 0 ≤ 4-(t:ℝ))]
      rw [show 4-((t:ℝ)+1) = 4-t-1 by ring]
    · rw [max_eq_right (by linarith : 4-(t:ℝ) ≤ 0),
        max_eq_right (by linarith : 4-((t:ℝ)+1) ≤ 0)]
      norm_num
-- Verify the deterministic specialization (zero demand, noise and load)
-- before comparing (23). At an assigned epoch the pair coincides, so the
-- shortest route distance is zero. The resulting charge uses c_M=1.
def F (x : ℝ) := x*(2-x)
def pax (t : ℕ) : ℝ := 0
def dev (t : ℕ) : ℝ := y t - y t
def speed (s : ℝ) : ℝ := 1*(1-0*0*s)
def delayCost (s : ℝ) (t : ℕ) : ℝ :=
  pax t * F (speed s/2)*max (dev t/1) 0 + 0*s*(s/(2*speed s))
def stopSpeed (t : ℕ) (l : ℝ) : ℝ :=
  if 0 < pax t then (1+max 0 (0/l*pax t*(2-1/l)))⁻¹ else 0
def operating (t : ℕ) (s : ℝ) : Prop :=
    speed s = 1 ∧ y (t+1) = y t + speed s + 0 ∧
    pax (t+1) = max (pax t*(1-F (speed s/2))) 0 + 0*s ∧
    dev (t+2) = (1-z t)*(y (t+2)-y (t+2)) ∧
    pax (t+2) = (1-z t)*pax (t+2)+z t*0 ∧
    delayCost s t = 0 ∧ 2/(1:ℝ)+0*pax (t+2)=2
def emptyRetirement (t : ℕ) : Prop :=
    let l := 2-retired t+retired 2
    l ≠ 0 ∧ stopSpeed t l = 0 ∧ retired (t+1) = retired t + stopSpeed t l ∧
    pax (t+1) = max (pax t*(1-F (stopSpeed t l/l))) 0
theorem noPassengers (t : ℕ) (s : ℝ) : operating t s ∧ emptyRetirement t := by
  norm_num [operating,emptyRetirement,speed,pax,dev,delayCost,y,retired,stopSpeed]
-- Necessary consequences of (23) at t=0 and t=1, and (10)–(11) at t'=2,
-- using one and the same y^R as printed. There is no restriction on
-- unobserved entries of this candidate standby path.
def printed (p : ℕ → ℝ) :=
  (∀ t, p (t+2) = z t * y (t+2)) ∧ (∀ j, 2 ≤ j → p (j+1) = p j + 0)
theorem positionConflict : ¬ ∃ p, printed p := by
  rintro ⟨p,h,g⟩
  have h0 := h 0
  have h1 := h 1
  norm_num [z,y] at h0 h1
  have g2 := g 2 (by decide)
  norm_num at g2
  linarith
-- The incompatibility persists even if (23) is only tested at true epochs.
theorem epochConflict :
    ¬ ∃ p : ℕ → ℝ, (∀ n : ℕ, p (2*n+2) = z (2*n) * y (2*n+2)) ∧
      (∀ j, 2 ≤ j → p (j+1) = p j + 0) := by
  rintro ⟨p,h,g⟩
  have a := h 0
  have b4 := h 1
  have c := g 2 (by decide)
  have d := g 3 (by decide)
  norm_num [z,y] at a b4 c d
  linarith
-- The conflicting extra epoch also gives a separate residual-time discrepancy.
theorem timeConflict : r 3 = 1 ∧
    r 3 ≠ (1-z 1)*max (r 1-2) 0 + z 1*2 := by norm_num [r,z]
theorem separation :
    (∀ t, eligible t) ∧ (∀ n, reserve (2*n) ∧ inside (2*n) ∧ z (2*n+1)=0) ∧
    b 0 = y 2 ∧ retired 2 = y 2 ∧ residual 2 = 2 ∧ ¬ ∃ p, printed p :=
  ⟨allChoices,everyEpoch,by norm_num [b,y],by norm_num [retired,y],
    by norm_num [residual],positionConflict⟩
#print axioms noPassengers
#print axioms allChoices
#print axioms everyEpoch
#print axioms operation
#print axioms positionConflict
#print axioms epochConflict
#print axioms timeConflict
#print axioms separation
end Bus502
end