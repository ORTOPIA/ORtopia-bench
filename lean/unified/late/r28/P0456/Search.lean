import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace R28Price

-- p = E P, d = E D, A = E P², B = E D², C = E(P D).
-- We only use necessary consequences of the common input assumptions.
-- No positive variance, nonzero denominator or uniqueness postulate.
structure Data where
  p : ℝ
  d : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  f : ℝ
  hd : 0 ≤ d
  hB : 0 < B
  hC : 0 ≤ C
  hD : d ^ 2 ≤ B
  hcov : C ^ 2 ≤ A * B
  hf : 0 ≤ f

variable (m : Data)
def s := Real.sqrt (m.B - m.d^2)
def b := m.A/4
def U := (m.p + (m.C*m.d - s m * Real.sqrt (m.A*m.B - m.C^2))/m.B)/2
def a (t : ℝ) := m.p/2 - t
def h (x : ℝ) := b m - x^2
def I (t : ℝ) := m.f ≤ t ∧ t ≤ U m
def cap (x : ℝ) := m.d + s m * x / Real.sqrt (h m x)
def value (x : ℝ) := m.d*x - s m * Real.sqrt (h m x) + m.C/2

-- Q(t) ≥ 0 is redundant at every defined point of the entire supplier
-- interval. This is important because the reference just prints (18).
theorem capNonneg (t : ℝ) (tu : t ≤ U m) (valid : 0 < h m (a m t)) :
    0 ≤ cap m (a m t) := by
  let x := a m t
  have hd := m.hd
  have hb := m.hB
  have hs : 0 ≤ s m := Real.sqrt_nonneg _
  have rpos : 0 < Real.sqrt (h m x) := Real.sqrt_pos.2 valid
  have rnon := le_of_lt rpos
  change 0 ≤ m.d + s m * x / Real.sqrt (h m x)
  apply (mul_le_mul_right rpos).mp
  rw [zero_mul, add_mul, div_mul_cancel₀ _ (ne_of_gt rpos)]
  rcases le_total 0 x with hx|hx
  · exact add_nonneg (mul_nonneg hd rnon) (mul_nonneg hs hx)
  have ub : -2*x*m.B ≤ m.C*m.d := by
    have ha : -2*x ≤ (m.C*m.d - s m * Real.sqrt (m.A*m.B - m.C^2))/m.B := by
      dsimp [x,a]
      unfold U at tu
      linarith only [tu]
    have h1 := (le_div_iff hb).mp ha
    exact le_trans h1 (sub_le_self _ (mul_nonneg hs (Real.sqrt_nonneg _)))
  have l : 0 ≤ -2*x*m.B := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num) hx) hb.le
  have u : 0 ≤ m.C*m.d := mul_nonneg m.hC hd
  have hh : (-2*x*m.B)^2 ≤ (m.C*m.d)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ub) (add_nonneg u l)]
  have h2 : m.B * x^2 ≤ (m.A/4) * m.d^2 := by
    apply (mul_le_mul_left hb).mp
    linarith only [hh, mul_le_mul_of_nonneg_right m.hcov (sq_nonneg m.d)]
  have sv : s m ^ 2 = m.B-m.d^2 := Real.sq_sqrt (sub_nonneg.mpr m.hD)
  have rv : Real.sqrt (h m x)^2 = m.A/4-x^2 := Real.sq_sqrt valid.le
  have compare : (- (s m*x))^2 ≤ (m.d * Real.sqrt (h m x))^2 := by
    rw [neg_sq, mul_pow, mul_pow, sv, rv]
    linarith only [h2]
  have ht : 0 ≤ m.d * Real.sqrt (h m x) := mul_nonneg hd rnon
  by_contra hcontra
  have hn : m.d * Real.sqrt (h m x) < -(s m*x) := by linarith only [hcontra]
  have hp : 0 < -(s m*x) - m.d*Real.sqrt (h m x) := sub_pos.mpr hn
  have hpp : 0 < -(s m*x) + m.d*Real.sqrt (h m x) := add_pos_of_pos_of_nonneg (lt_of_le_of_lt ht hn) ht
  linarith only [compare, mul_pos hp hpp]

-- Each side is a graph of defined values. In particular no value at a
-- singular point of the response may be used by a global comparison.
def refGraph (t q v : ℝ) :=
  I m t ∧ 0 < h m (a m t) ∧
  q = m.d + (a m t / Real.sqrt (h m (a m t))) * s m ∧
  v = (a m t)*m.d - s m * Real.sqrt (h m (a m t)) + m.C/2 ∧
  (t = U m → v = 0)

def direct (t q v : ℝ) :=
  0 ≤ t ∧ t ≤ U m ∧ 0 < h m (a m t) ∧
  q = cap m (a m t) ∧ 0 ≤ q ∧ v = value m (a m t) ∧ (t = U m → v = 0)

theorem supplierGraph (t q v : ℝ) :
    refGraph m t q v ↔ (I m t ∧ direct m t q v) := by
  have he : m.d + (a m t / Real.sqrt (h m (a m t))) * s m = cap m (a m t) := by
    unfold cap
    ring
  unfold refGraph
  rw [he, mul_comm (a m t) m.d]
  constructor
  · rintro ⟨i,hp,rfl,hv,hz⟩
    exact ⟨i,le_trans m.hf i.1,i.2,hp,rfl,capNonneg m t i.2 hp,hv,hz⟩
  · rintro ⟨i,_,_,hp,hq,_,hv,hz⟩
    exact ⟨i,hp,hq,hv,hz⟩

-- (19) and price. Every competitor, including the endpoints, must admit
-- a response. Undefined cases are never deleted to improve the maximum.
def W (g : ℝ → ℝ → ℝ → Prop) (share w : ℝ) :=
  ∃ q v, g w q v ∧ ∀ t, I m t → ∃ u z, g t u z ∧
      (t-m.f)*u + share*z ≤ (w-m.f)*q + share*v

theorem allShares (share w : ℝ) :
    W m (refGraph m) share w ↔ W m (fun t q v => I m t ∧ direct m t q v) share w := by
  simp only [W,supplierGraph]

def zeroRef (w : ℝ) := m.f < w ∧ w ≤ U m ∧ W m (refGraph m) 0 w
def zeroSub (w : ℝ) := m.f < w ∧ w ≤ U m ∧
  W m (fun t q v => I m t ∧ direct m t q v) 0 w

-- Relationship between the full alpha interval and all calls to (18).
theorem priceRange (w x : ℝ) (hw : w ≤ U m)
    (xx : a m w ≤ x ∧ x ≤ a m m.f) : I m (m.p/2-x) := by
  unfold a at xx
  unfold I
  constructor <;> linarith [xx.1,xx.2]

-- Expressions (21)–(22). For y>0 write y^(3/2) as y√y on the
-- reference side and (√y)^3 on the manuscript side.
def refOut (w x t q gamma profit : ℝ) :=
  m.p/2-w ≤ x ∧ x ≤ m.p/2-m.f ∧ t = m.p/2-x ∧
  0 < b m - x^2 ∧ q = m.d + x / Real.sqrt (b m-x^2) * s m ∧
  q*((b m-x^2)*Real.sqrt (b m-x^2)) ≠ 0 ∧
  let ratio := ((m.p/2-m.f-x)*s m*b m)/(q*((b m-x^2)*Real.sqrt (b m-x^2)))
  gamma = 1-ratio ∧ profit = ratio * (x*m.d-s m*Real.sqrt (b m-x^2)+m.C/2)

def subOut (w x t q gamma profit : ℝ) :=
  a m w ≤ x ∧ x ≤ a m m.f ∧ t = m.p/2-x ∧
  0 < h m x ∧ q = cap m x ∧ q * (Real.sqrt (h m x))^3 ≠ 0 ∧
  let r := ((m.p/2-m.f-x)*s m*b m)/(q * (Real.sqrt (h m x))^3)
  gamma = 1-r ∧ profit = r * value m x

theorem allPoints (w x t q gamma profit : ℝ) :
    refOut m w x t q gamma profit ↔ subOut m w x t q gamma profit := by
  by_cases hx : 0 < b m-x^2
  · have hh : (Real.sqrt (b m-x^2))^3 = (b m-x^2)*Real.sqrt (b m-x^2) := by
      rw [pow_succ, Real.sq_sqrt hx.le]
    have eq : x / Real.sqrt (b m-x^2) * s m = s m*x / Real.sqrt (b m-x^2) := by ring
    simp only [refOut,subOut,a,cap,h,value,hh,eq,mul_comm x m.d]
  · simp only [refOut,subOut,a,h,hx,and_false,false_and]

-- No selection of the no-share optimizer is made by the proof. Equality
-- holds for each branch w, each candidate x and each recovered contract.
def opt (endpoint : ℝ → Prop) (out : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (w x t q g profit : ℝ) :=
  endpoint w ∧ out w x t q g profit ∧
    ∀ y, a m w ≤ y → y ≤ a m m.f →
      ∃ T Q G V, out w y T Q G V ∧ V ≤ profit

theorem contracts (w x t q g profit : ℝ) :
    opt m (zeroRef m) (refOut m) w x t q g profit ↔
    opt m (zeroSub m) (subOut m) w x t q g profit := by
  simp only [opt,zeroRef,zeroSub,allShares,allPoints]

#print axioms capNonneg
#print axioms supplierGraph
#print axioms allShares
#print axioms priceRange
#print axioms allPoints
#print axioms contracts
end R28Price
end
