import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace R28Fare
variable {n : ℕ}
abbrev Offer (n : ℕ) := Finset (Fin n)
structure Data (n : ℕ) where
  fare : Fin n → ℝ
  p : Offer n → Fin n → ℝ
  p0 : Offer n → ℝ
  l : ℝ
  top : ℝ
  arr0 : 0 ≤ l
  arr1 : l ≤ 1
  top0 : 0 ≤ top
  fare0 : ∀ j, 0 ≤ fare j
  fare1 : ∀ j, fare j ≤ top
  p0lower : ∀ S, 0 ≤ p0 S
  lower : ∀ S j, 0 ≤ p S j
  prob : ∀ S, (∑ j ∈ S, p S j) + p0 S = 1

-- All menus, including the empty and full sets. The proof below works
-- even without using any regularity of product preferences or nesting.
variable (d : Data n)
def Q (S : Offer n) := ∑ j ∈ S, d.p S j
def R (S : Offer n) := ∑ j ∈ S, d.p S j * d.fare j
def rm (S : Offer n) := ∑ j ∈ S, d.fare j * d.p S j

theorem reward (S : Offer n) : rm d S = R d S := by
  unfold rm R
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem coeff (S : Offer n) : 0 ≤ Q d S ∧ Q d S ≤ 1 ∧ 0 ≤ R d S ∧ R d S ≤ d.top * Q d S := by
  have pr : Q d S + d.p0 S = 1 := d.prob S
  refine ⟨Finset.sum_nonneg (fun j _ => d.lower S j),by linarith [d.p0lower S],
     Finset.sum_nonneg (fun j _ => mul_nonneg (d.lower S j) (d.fare0 j)),?_⟩
  rw [mul_comm d.top, Q, Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (d.fare1 j) (d.lower S j))

def Simplex (w : Offer n → ℝ) := (∀ S, 0 ≤ w S) ∧ (∑ S, w S) = 1
def mix (w u : Offer n → ℝ) := ∑ S, w S * u S
def nondom (S : Offer n) := ¬ ∃ w, Simplex w ∧
  ((Q d S ≥ mix w (Q d) ∧ R d S < mix w (R d)) ∨
   (Q d S > mix w (Q d) ∧ R d S ≤ mix w (R d)))
def retain (S : Offer n) := ¬ ∃ w, Simplex w ∧
  ((mix w (Q d) ≤ Q d S ∧ mix w (rm d) > rm d S) ∨
   (mix w (Q d) < Q d S ∧ mix w (rm d) ≥ rm d S))

theorem retained (S : Offer n) : retain d S ↔ nondom d S := by
  rw [retain,nondom,show rm d = R d from funext (reward d)]

theorem empty : nondom d ∅ := by
  rintro ⟨w,hw,h⟩
  have lo : 0 ≤ mix w (Q d) := Finset.sum_nonneg (fun S _ => mul_nonneg (hw.1 S) (coeff d S).1)
  have hi : mix w (R d) ≤ d.top * mix w (Q d) := by
    unfold mix
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S _
    rw [mul_left_comm d.top]
    exact mul_le_mul_of_nonneg_left (coeff d S).2.2.2 (hw.1 S)
  have q : Q d ∅ = 0 := by simp [Q]
  have r : R d ∅ = 0 := by simp [R]
  rw [q,r] at h
  rcases h with h|h
  · have e := le_antisymm h.1 lo
    rw [e,mul_zero] at hi
    exact (not_lt.mpr hi) h.2
  · exact (not_lt.mpr lo) h.1

-- Any enumeration in the prescribed order. An index is retained even
-- if another index has the same R and Q. Both order tests are non-strict.
def family (m : ℕ) (S : Fin m → Offer n) (good : Offer n → Prop) (r : Offer n → ℝ) :=
  Function.Injective S ∧ (∀ U, good U ↔ ∃ i, S i = U) ∧
    ∀ i j, i ≤ j → Q d (S i) ≤ Q d (S j) ∧ r (S i) ≤ r (S j)

theorem enumeration (m : ℕ) (S : Fin m → Offer n) :
    family d m S (nondom d) (R d) ↔
      family d m S (retain d) (rm d) ∧ retain d ∅ ∧ 0 < m := by
  rw [show retain d = nondom d from funext (fun U => propext (retained d U)),
      show rm d = R d from funext (reward d)]
  refine ⟨fun h => ⟨h,empty d,?_⟩,fun h => h.1⟩
  obtain ⟨i,_⟩ := (h.2.1 ∅).mp (empty d)
  exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt

-- Reference line 30 defines V_t(x) as the maximum expected receipts
-- during the remaining t periods. At t=0 the only period history is
-- empty. The empty offer schedule is available. Its expected sum is
-- zero for any distribution because the period sum is empty.
def zeroRevenue (receipts : Fin 0 → ℝ) := ∑ i, receipts i
def maximumEmpty (v : ℝ) :=
  (∃ f, v = zeroRevenue f) ∧ ∀ f, zeroRevenue f ≤ v

theorem corner (v : ℝ) : maximumEmpty v ↔ v = 0 := by
  have z (f : Fin 0 → ℝ) : zeroRevenue f = 0 := by simp [zeroRevenue]
  constructor
  · rintro ⟨⟨f,rfl⟩,_⟩; exact z f
  · rintro rfl; exact ⟨⟨fun _ => 0,(z _).symm⟩,fun f => le_of_eq (z f)⟩

abbrev Table := ℕ → ℕ → ℝ
def printed (T C : ℕ) (V : Table) :=
  (∀ t, 0 < t → t ≤ T → V t 0 = 0) ∧ (∀ x, 0 < x → x ≤ C → V 0 x = 0)
def boundary (T C : ℕ) (V : Table) :=
  (∀ t, t ≤ T → V t 0 = 0) ∧ (∀ x, x ≤ C → V 0 x = 0)

theorem endpoints (T C : ℕ) (V : Table) :
    printed T C V ∧ maximumEmpty (V 0 0) ↔ boundary T C V := by
  rw [corner]
  constructor
  · rintro ⟨⟨ht,hx⟩,h⟩
    constructor
    · intro t u; cases t
      · exact h
      · exact ht _ (Nat.succ_pos _) u
    · intro x u; cases x
      · exact h
      · exact hx _ (Nat.succ_pos _) u
  · exact fun h => ⟨⟨fun t _ => h.1 t,fun x _ => h.2 x⟩,h.1 0 (Nat.zero_le _)⟩

-- (7) and the expected return of the original transition kernel,
-- integrated by summing its no-sale and each individual sale branch.
def delta (S : Offer n) (a b : ℝ) := d.l * (R d S - Q d S * (a-b))
def G (S : Offer n) (a b : ℝ) :=
    (1-d.l+d.l*d.p0 S)*a + ∑ j ∈ S, d.l*d.p S j*(d.fare j+b)
theorem expectation (S : Offer n) (a b : ℝ) :
    G d S a b = a + delta d S a b := by
  have h : d.p0 S = 1 - Q d S := by unfold Q; linarith [d.prob S]
  unfold G delta
  rw [h]
  have r : (∑ j ∈ S, d.l*d.p S j*(d.fare j+b)) = d.l*R d S + d.l*b*Q d S := by
    unfold R Q
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [r]
  ring

variable {m : ℕ} (S : Fin m → Offer n)

def printedStep (chosen : Fin m) (a b v : ℝ) :=
  (∀ i, delta d (S i) a b ≤ delta d (S chosen) a b) ∧
  v = delta d (S chosen) a b + a
def submittedStep (chosen : Fin m) (a b v : ℝ) :=
  v = G d (S chosen) a b ∧ (∀ i, G d (S i) a b ≤ G d (S chosen) a b)

theorem step (chosen : Fin m) (a b v : ℝ) :
    printedStep d S chosen a b v ↔ submittedStep d S chosen a b v := by
  simp only [printedStep,submittedStep,expectation,add_le_add_iff_left]
  rw [add_comm (delta d (S chosen) a b) a, and_comm]

theorem oneBound (U : Offer n) (a b v : ℝ) (h : v = G d U a b)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (t x : ℕ)
    (at' : a ≤ d.top*t) (ax : a ≤ d.top*(x+1:ℕ))
    (bt : b ≤ d.top*t) (bx : b ≤ d.top*x) :
    0 ≤ v ∧ v ≤ d.top*(t+1:ℕ) ∧ v ≤ d.top*(x+1:ℕ) := by
  obtain ⟨q0,q1,r0,r1⟩ := coeff d U
  have p := mul_nonneg d.arr0 q0
  have p1 := mul_le_mul_of_nonneg_left q1 d.arr0
  have np : 0 ≤ 1-d.l*Q d U := by linarith [d.arr1]
  have pos := mul_nonneg d.arr0 r0
  have rev := mul_le_mul_of_nonneg_left r1 d.arr0
  rw [expectation] at h
  unfold delta at h
  have vv : v = (1-d.l*Q d U)*a + d.l*Q d U*b + d.l*R d U := by
    rw [h]; ring
  refine ⟨by rw [vv]; exact add_nonneg (add_nonneg (mul_nonneg np a0) (mul_nonneg p b0)) pos,?_,?_⟩
  · push_cast
    linarith only [vv,rev,mul_le_mul_of_nonneg_left at' np,mul_le_mul_of_nonneg_left bt p,
      mul_nonneg np d.top0]
  · push_cast at ax ⊢
    linarith only [vv,rev,mul_le_mul_of_nonneg_left ax np,mul_le_mul_of_nonneg_left bx p]

def run (g : Fin m → ℝ → ℝ → ℝ → Prop) (T C : ℕ) (k : ℕ → ℕ → Fin m) (V : Table) :=
  ∀ t x, t < T → x < C → g (k t x) (V t (x+1)) (V t x) (V (t+1) (x+1))

def bounded (T C : ℕ) (V : Table) :=
  ∀ t x, t ≤ T → x ≤ C → 0 ≤ V t x ∧ V t x ≤ d.top * (min t x : ℕ)

theorem bounds (T C : ℕ) (k : ℕ → ℕ → Fin m) (V : Table)
    (e : boundary T C V) (h : run (submittedStep d S) T C k V) : bounded d T C V := by
  have ind : ∀ t x, t ≤ T → x ≤ C → 0 ≤ V t x ∧ V t x ≤ d.top*t ∧ V t x ≤ d.top*x := by
    intro t
    induction t with
    | zero =>
      intro x _ hx
      rw [e.2 x hx]
      exact ⟨le_rfl, mul_nonneg d.top0 (Nat.cast_nonneg _),mul_nonneg d.top0 (Nat.cast_nonneg _)⟩
    | succ t ih =>
      intro x ht hx
      cases x with
      | zero =>
        rw [e.1 _ ht]
        exact ⟨le_rfl, mul_nonneg d.top0 (Nat.cast_nonneg _),mul_nonneg d.top0 (Nat.cast_nonneg _)⟩
      | succ x =>
        obtain ⟨alo,at',ax⟩ := ih (x+1) (Nat.le_of_succ_le ht) hx
        obtain ⟨blo,bt,bx⟩ := ih x (Nat.le_of_succ_le ht) (Nat.le_of_succ_le hx)
        exact oneBound d _ _ _ _ (h t x ht hx).1 alo blo t x at' ax bt bx
  intro t x ht hx
  obtain ⟨a,b,c⟩ := ind t x ht hx
  rcases le_total t x with l|l
  · rw [min_eq_left l]; exact ⟨a,b⟩
  · rw [min_eq_right l]; exact ⟨a,c⟩

-- k t x is the action index at (t+1,x+1), a zero-based encoding of the
-- reference enumeration. The function is unconstrained off the grid.
def Ref (T C : ℕ) (k : ℕ → ℕ → Fin m) (V : Table) (profit : ℝ) :=
  family d m S (nondom d) (R d) ∧
  (printed T C V ∧ maximumEmpty (V 0 0)) ∧
  run (printedStep d S) T C k V ∧ profit = V T C
def Sub (T C : ℕ) (k : ℕ → ℕ → Fin m) (V : Table) (profit : ℝ) :=
  (family d m S (retain d) (rm d) ∧ retain d ∅ ∧ 0 < m) ∧
  boundary T C V ∧ run (submittedStep d S) T C k V ∧ bounded d T C V ∧ profit = V T C

theorem allSchedules (T C : ℕ) (k : ℕ → ℕ → Fin m) (V : Table) (profit : ℝ) :
    Ref d S T C k V profit ↔ Sub d S T C k V profit := by
  unfold Ref Sub
  rw [enumeration,endpoints]
  have f : printedStep d S = submittedStep d S :=
    funext fun j => funext fun a => funext fun b => funext fun v => propext (step d S j a b v)
  rw [f]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,bounds d S T C k V h.2.1 h.2.2.1,h.2.2.2⟩,
         fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩⟩

theorem uniqueIncome (T C : ℕ) (k j : ℕ → ℕ → Fin m) (V W : Table) (v w : ℝ)
    (h : Ref d S T C k V v) (g : Sub d S T C j W w) : v = w := by
  have r := (allSchedules d S T C k V v).mp h
  have e : ∀ t x, t ≤ T → x ≤ C → V t x = W t x := by
    intro t
    induction t with
    | zero => intro x _ hx; rw [r.2.1.2 x hx,g.2.1.2 x hx]
    | succ t ih =>
      intro x ht hx
      cases x with
      | zero => rw [r.2.1.1 _ ht,g.2.1.1 _ ht]
      | succ x =>
        have a := r.2.2.1 t x ht hx
        have b := g.2.2.1 t x ht hx
        unfold submittedStep at a b
        rw [ih (x+1) (Nat.le_of_succ_le ht) hx, ih x (Nat.le_of_succ_le ht) (Nat.le_of_succ_le hx)] at a
        rw [a.1,b.1]
        exact le_antisymm (b.2 _) (a.2 _)
  rw [r.2.2.2.2,g.2.2.2.2,e T C le_rfl le_rfl]

-- Sensitivity of the isolated printed recursion if the definition on
-- line 30 is dropped. For one product with fare 1 and purchase certain,
-- Q = R for both menus; no mixture can dominate either one. The empty
-- offer pays 0 and the full offer pays 1 + z at t=x=1, z=V_0(0).
def one : Data 1 where
  fare := fun _ => 1
  p := fun J j => if j ∈ J then 1 else 0
  p0 := fun J => if (0 : Fin 1) ∈ J then 0 else 1
  l := 1
  top := 1
  arr0 := by norm_num
  arr1 := le_rfl
  top0 := by norm_num
  fare0 := fun _ => by norm_num
  fare1 := fun _ => le_rfl
  p0lower := by intro J; by_cases h : (0 : Fin 1) ∈ J <;> norm_num [h]
  lower := by intro J j; by_cases h : j ∈ J <;> norm_num [h]
  prob := by
    intro J
    by_cases h : (0 : Fin 1) ∈ J
    · have he : J = {0} := by
        ext i; rw [Subsingleton.elim i (0 : Fin 1)]; simp [h]
      rw [he]; simp
    · have he : J = ∅ := by
        ext i; rw [Subsingleton.elim i (0 : Fin 1)]; simp [h]
      rw [he]; simp

lemma both (J : Offer 1) : nondom one J := by
  have eq : R one = Q one := by funext U; simp [R,Q,one]
  unfold nondom
  rw [eq]
  rintro ⟨w,_,h|h⟩
  · exact (not_lt.mpr h.1) h.2
  · exact (not_lt.mpr h.2) h.1

theorem missingCornerMatters :
    nondom one ∅ ∧ nondom one {0} ∧
    delta one ∅ 0 0 < delta one {0} 0 0 ∧
    delta one {0} 0 (-2) < delta one ∅ 0 (-2) ∧
    ¬ maximumEmpty (-2) := by
  refine ⟨both _,both _,?_⟩
  rw [corner]
  norm_num [delta,one,Q,R]

#print axioms retained
#print axioms empty
#print axioms enumeration
#print axioms corner
#print axioms endpoints
#print axioms expectation
#print axioms step
#print axioms bounds
#print axioms allSchedules
#print axioms uniqueIncome
#print axioms missingCornerMatters
end R28Fare
end
