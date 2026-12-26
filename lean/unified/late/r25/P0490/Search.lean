
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Lebesgue
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Search490

-- parameters, demandLaw, root. T = 2, L = 1, h = c = 1.
def demand (b : Bool) : ℝ := if b then 2 else 1
def mass (a b z : ℝ) : ℝ := ((if z = a then 1 else 0) + (if z = b then 1 else 0)) / 2
def root (i x : ℝ) : Prop :=
  0 ≤ i ∧ 0 ≤ x ∧ ((∃ b : ℝ, 0 < b ∧ ∀ z, mass 1 2 z = mass 0 b z) → i = 0 ∧ x = 0)
theorem allowed : root 10 0 ∧ root 0 0 ∧
    (∀ z, mass 1 2 z < 1) ∧ ((1:ℝ)^3 + 2^3)/2 = 9/2 := by
  have hn : ¬ ∃ b : ℝ, 0 < b ∧ ∀ z, mass 1 2 z = mass 0 b z := by
    rintro ⟨b, hb, h⟩
    have h0 := h 0
    norm_num [mass, ne_of_lt hb] at h0
  refine ⟨⟨by norm_num, le_rfl, fun h => False.elim (hn h)⟩,
    ⟨le_rfl, le_rfl, fun _ => ⟨rfl, rfl⟩⟩, ?_, by norm_num⟩
  intro z
  by_cases e : z = 1
  · norm_num [mass, e]
  by_cases f : z = 2 <;> norm_num [mass, e, f]

-- receive, order, cutoff, shift, balance, charge, total.
-- These are the realized orders, so a bound universal in a and b covers all feedback policies.
def stock (i a d : ℝ) := max (i + a - d) 0
def charge (i a d : ℝ) := stock i a d + max (-(i + a - d)) 0
def bill (i a b d e f : ℝ) :=
  let j := stock i 0 d
  charge j a e + charge (stock j a e) b f

lemma bounds (b : Bool) : 1 ≤ demand b ∧ demand b ≤ 2 := by
  cases b <;> norm_num [demand]

theorem separate (d e f : Bool) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bill 0 0 0 (demand d) (demand e) (demand f) ≤ 4 ∧
    10 ≤ bill 10 a b (demand d) (demand e) (demand f) ∧
    bill 0 1 0 (demand d) (demand e) (demand f) <
      bill 0 0 0 (demand d) (demand e) (demand f) ∧
    bill 10 a b (demand d) (demand e) (demand f) =
      bill 10 0 0 (demand d) (demand e) (demand f) + 2*a + b := by
  obtain ⟨hd,hd'⟩ := bounds d
  obtain ⟨he,he'⟩ := bounds e
  obtain ⟨hf,hf'⟩ := bounds f
  have h₀ : bill 0 0 0 (demand d) (demand e) (demand f) = demand e + demand f := by
    simp [bill, charge, stock, max_eq_right (show -demand d ≤ 0 by linarith),
      max_eq_right (show -demand e ≤ 0 by linarith), max_eq_right (show -demand f ≤ 0 by linarith),
      max_eq_left (show 0 ≤ demand e by linarith), max_eq_left (show 0 ≤ demand f by linarith)]
  have h₁ : bill 0 1 0 (demand d) (demand e) (demand f) = demand e - 1 + demand f := by
    simp [bill, charge, stock, max_eq_right (show -demand d ≤ 0 by linarith),
      max_eq_right (show 1 - demand e ≤ 0 by linarith), max_eq_right (show -demand f ≤ 0 by linarith),
      max_eq_left (show 0 ≤ demand e - 1 by linarith), max_eq_left (show 0 ≤ demand f by linarith)]
  have hi (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      bill 10 u v (demand d) (demand e) (demand f) =
      20 - 2 * demand d - 2 * demand e - demand f + 2*u + v := by
    simp only [bill, charge, stock, add_zero,
      max_eq_left (show 0 ≤ 10 - demand d by linarith),
      max_eq_left (show 0 ≤ 10 - demand d + u - demand e by linarith),
      max_eq_right (show -(10 - demand d + u - demand e) ≤ 0 by linarith),
      max_eq_left (show 0 ≤ 10 - demand d + u - demand e + v - demand f by linarith),
      max_eq_right (show -(10 - demand d + u - demand e + v - demand f) ≤ 0 by linarith)]
    ring
  rw [h₀, h₁, hi a b ha hb, hi 0 0 le_rfl le_rfl]
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
def expected (i : ℝ) (a b : Ω → ℝ) (d e f : Ω → Bool) :=
  ∫⁻ w, ENNReal.ofReal (bill i (a w) (b w) (demand (d w)) (demand (e w)) (demand (f w))) ∂P

-- Uniform even in the choice of coupling, hence also for joint with i.i.d. demands and fresh seeds.
theorem expected_gap (a b : Ω → ℝ) (ha : ∀ w, 0 ≤ a w) (hb : ∀ w, 0 ≤ b w)
    (d e f : Ω → Bool) :
    expected P 0 (fun _ => 0) (fun _ => 0) d e f ≤ ENNReal.ofReal 4 ∧
    ENNReal.ofReal 10 ≤ expected P 10 a b d e f := by
  constructor
  · calc
      _ ≤ ∫⁻ _w, ENNReal.ofReal 4 ∂P := by
        apply lintegral_mono
        intro w
        exact ENNReal.ofReal_le_ofReal (separate (d w) (e w) (f w) (a w) (b w) (ha w) (hb w)).1
      _ = _ := by simp
  · calc
      _ = ∫⁻ _w, ENNReal.ofReal 10 ∂P := by simp
      _ ≤ _ := by
        apply lintegral_mono
        intro w
        exact ENNReal.ofReal_le_ofReal (separate (d w) (e w) (f w) (a w) (b w) (ha w) (hb w)).2.1

#print axioms allowed
#print axioms separate
#print axioms expected_gap
end Search490

-- Start of r23 mathematical audit
namespace R23Inventory
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

-- Zero-based periods and slots: the positive lead time is L+1.
abbrev State (L : ℕ) := ℝ × (Fin (L+1) → ℝ)
structure Rule (L : ℕ) where
  f : ℕ → State L × ℝ → ℝ
  b : ∀ t, Measurable (f t)
  pos : ∀ t x, 0 ≤ f t x
variable {L : ℕ}
def order (T : ℕ) (π : Rule L) (u : ℕ → ℝ) (t : ℕ) (s : State L) :=
  if t < T then π.f t (s,u t) else 0
def receive (s : State L) := s.1 + s.2 0
def lost (s : State L) (d : ℝ) := max (d-receive s) 0
def shift (s : State L) (a : ℝ) (i : Fin (L+1)) :=
  if h : i.val < L then s.2 ⟨i.val+1,by omega⟩ else a
def move (s : State L) (a d : ℝ) : State L := (max (receive s-d) 0,shift s a)
def charge (h c : ℝ) (s : State L) (d : ℝ) := h * max (receive s-d) 0 + c * lost s d
def path (T : ℕ) (π : Rule L) (u d : ℕ → ℝ) (s : State L) : ℕ → State L
  | 0 => s
  | t+1 =>
    let prev := path T π u d s t
    move prev (order T π u t prev) (d t)

variable (T : ℕ) (π : Rule L) (u d : ℕ → ℝ) (s : State L)
theorem exclusive (a v : ℝ) : 0 ≤ (move s a v).1 ∧ 0 ≤ lost s v ∧
    (move s a v).1 * lost s v = 0 ∧
    (move s a v).1 - lost s v = receive s - v := by
  simp only [move,lost]
  rcases le_total (receive s) v with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    exact ⟨le_rfl,sub_nonneg.mpr h,zero_mul _,by ring⟩
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    exact ⟨sub_nonneg.mpr h,le_rfl,mul_zero _,by ring⟩

theorem delayed (n k i : ℕ) (h : i+k ≤ L) :
    (path T π u d s (n+k)).2 ⟨i,by omega⟩ = (path T π u d s n).2 ⟨i+k,by omega⟩ := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [show n+k.succ = (n+k)+1 by omega,path]
    simp only [move,shift,dif_pos (show i < L by omega)]
    exact (ih (i+1) (by omega)).trans (congrArg _ (Fin.ext (by dsimp; omega)))

theorem arrival (n : ℕ) :
    (path T π u d s (n+(L+1))).2 0 = order T π u n (path T π u d s n) ∧
    (T ≤ n → (path T π u d s (n+(L+1))).2 0 = 0) := by
  have fact := delayed T π u d s (n+1) L 0 (by omega)
  rw [show n+1+L=n+(L+1) by omega] at fact
  change (path T π u d s (n+(L+1))).2 0 = (path T π u d s (n+1)).2 ⟨0+L,by omega⟩ at fact
  rw [fact,path]
  simp [move,shift]
  intro hn
  simp [order,not_lt.mpr hn]

theorem nonanticipating (u' d' : ℕ → ℝ) (t : ℕ)
    (pastD : ∀ k, k < t → d k = d' k)
    (pastU : ∀ k, k < t → u k = u' k) :
    path T π u d s t = path T π u' d' s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp := ih (fun k hk => pastD k (by omega)) (fun k hk => pastU k (by omega))
    rw [path,path]
    simp only [hp,order,pastU t (by omega),pastD t (by omega)]

def graph (x : ℕ → State L) := x 0 = s ∧ ∀ t,
    (x (t+1)).1 = max (receive (x t)-d t) 0 ∧
    (x (t+1)).2 (Fin.last L) = order T π u t (x t) ∧
    ∀ i : Fin L, (x (t+1)).2 i.castSucc = (x t).2 i.succ

theorem graph_iff (x : ℕ → State L) : graph T π u d s x ↔ x = path T π u d s := by
  constructor
  · rintro ⟨h₀,he⟩
    funext t
    induction t with
    | zero => exact h₀
    | succ t ih =>
      rw [path]
      dsimp only
      rw [← ih]
      refine Prod.ext (he t).1 ?_
      funext i
      cases i using Fin.lastCases with
      | last => simpa [move,shift] using (he t).2.1
      | cast i => simpa [move,shift,i.isLt] using (he t).2.2 i
  · rintro rfl
    refine ⟨rfl,?_⟩
    intro t
    refine ⟨rfl,?_,?_⟩
    · simp [path,move,shift]
    · intro i
      simp [path,move,shift,i.isLt]
      rfl

variable {Ω : Type} [MeasurableSpace Ω]
def total (P : Measure Ω) (h c : ℝ) (D : Ω → ℕ → ℝ) (X : Ω → ℕ → State L) :=
  ∫⁻ w, ENNReal.ofReal (∑ t ∈ Finset.Ico (L+1) (T+(L+1)),
    charge h c (X w t) (D w t)) ∂P
theorem same_bill (P : Measure Ω) (h c : ℝ) (U D : Ω → ℕ → ℝ) (X : Ω → ℕ → State L)
    (valid : ∀ w, graph T π (U w) (D w) s (X w)) :
    total T P h c D X = total T P h c D (fun w => path T π (U w) (D w) s) := by
  have eq : X = fun w => path T π (U w) (D w) s :=
    funext fun w => (graph_iff _ _ _ _ _ _).mp (valid w)
  rw [eq]
#print axioms exclusive
#print axioms delayed
#print axioms arrival
#print axioms nonanticipating
#print axioms graph_iff
#print axioms same_bill
end
end R23Inventory

-- Start R24
namespace Inventory24
open R23Inventory MeasureTheory
open scoped ENNReal
noncomputable section
variable {L : ℕ}
def valid (s : State L) := 0 ≤ s.1 ∧ ∀ i, 0 ≤ s.2 i
def clip (s : State L) : State L := (max s.1 0,fun i => max (s.2 i) 0)
def prepare (z : State L × ℝ) : State L × ℝ :=
  (clip z.1, min (max z.2 0) 1)
theorem meas : Measurable (prepare (L:=L)) := by
  change Measurable (fun z : State L × ℝ =>
    ((max z.1.1 0,fun i => max (z.1.2 i) 0),min (max z.2 0) 1))
  exact ((measurable_fst.fst.max measurable_const).prod_mk
    (measurable_pi_lambda _ (fun i =>
      ((measurable_pi_apply i).comp measurable_fst.snd).max measurable_const))).prod_mk
    ((measurable_snd.max measurable_const).min measurable_const)

def legalPoint (z : State L × ℝ) := valid z.1 ∧ z.2 ∈ Set.Icc (0:ℝ) 1
def restricted (L : ℕ) := {z : State L × ℝ // legalPoint z}
def point (z : State L × ℝ) : {y : State L × ℝ // legalPoint y} :=
  ⟨prepare z,⟨⟨le_max_right _ _,fun _ => le_max_right _ _⟩,
    le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩⟩
structure LocalRule (L : ℕ) where
  f : ℕ → {y : State L × ℝ // legalPoint y} → ℝ
  meas : ∀ t, Measurable (f t)
  nn : ∀ t y, 0 ≤ f t y
def extend (r : LocalRule L) : Rule L where
  f := fun t z => r.f t (point z)
  b := fun t => (r.meas t).comp (meas.subtype_mk)
  pos := fun t z => r.nn t _
def restrict (r : Rule L) : LocalRule L where
  f := fun t z => r.f t z.val
  meas := fun t => (r.b t).comp measurable_subtype_coe
  nn := fun t z => r.pos t _
theorem legal_path (T : ℕ) (r : Rule L) (u d : ℕ → ℝ) (n : ℕ) :
    valid (path T r u d 0 n) := by
  induction n with
  | zero => exact ⟨le_rfl,fun _ => le_rfl⟩
  | succ n ih =>
    rw [path]
    refine ⟨le_max_right _ _,?_⟩
    intro i
    simp only [move,shift]
    split
    · exact ih.2 _
    · unfold order; split
      · exact r.pos _ _
      · exact le_rfl

theorem preserve (T : ℕ) (r : Rule L) (u d : ℕ → ℝ) (hu : ∀ t, u t ∈ Set.Icc (0:ℝ) 1) :
    path T (extend (restrict r)) u d 0 = path T r u d 0 := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hv := legal_path T r u d n
    have ep : prepare (path T r u d 0 n,u n) = (path T r u d 0 n,u n) := by
      simp [prepare,clip,max_eq_left hv.1,fun i => max_eq_left (hv.2 i),
        max_eq_left (hu n).1,min_eq_left (hu n).2]
    rw [path,path]
    simp only [ih]
    simp only [order,extend,restrict,point,ep]

variable {Ω : Type} [MeasurableSpace Ω]
theorem optimum (L T : ℕ) (P : Measure Ω) (h c : ℝ) (U D : Ω → ℕ → ℝ)
    (hu : ∀ w t, U w t ∈ Set.Icc (0:ℝ) 1) :
    (⨅ r : Rule L, total T P h c D (fun w => path T r (U w) (D w) 0)) =
    sInf {a | ∃ (r : LocalRule L) (X : Ω → ℕ → State L),
      (∀ w, graph T (extend r) (U w) (D w) 0 (X w)) ∧ total T P h c D X = a} := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨r,X,hx,rfl⟩
    rw [same_bill T (extend r) 0 P h c U D X hx]
    exact iInf_le _ (extend r)
  · apply le_iInf
    intro r
    apply sInf_le
    refine ⟨restrict r,_,?_,rfl⟩
    intro w
    exact (graph_iff _ _ _ _ _ _).mpr (preserve T r _ _ (hu w)).symm
#print axioms meas
#print axioms legal_path
#print axioms preserve
#print axioms optimum
end
end Inventory24

namespace Split490
noncomputable section
open MeasureTheory Set R23Inventory
variable {L : ℕ} {Ω : Type} [MeasurableSpace Ω]
  (T : ℕ) (r : Rule L)
  (S : Ω → State L) (U D : Ω → ℕ → ℝ)
def record (w : Ω) (n : ℕ) :=
  let s := path T r (U w) (D w) (S w) n
  (s,receive s,order T r (U w) n s)
theorem measurable_record (ms : Measurable S) (mu : Measurable U)
    (md : Measurable D) (t : ℕ) :
    Measurable (fun w => record T r S U D w t) := by
  have ord (g : Ω → State L) (mg : Measurable g) (n : ℕ) :
      Measurable (fun w => order T r (U w) n (g w)) := by
    by_cases h : n < T
    · simp only [order,if_pos h]
      exact (r.b n).comp (mg.prod_mk ((measurable_pi_apply n).comp mu))
    · simp only [order,if_neg h]
      exact measurable_const
  have arr (g : Ω → State L) (mg : Measurable g) :
      Measurable (fun w => receive (g w)) :=
    mg.fst.add ((measurable_pi_apply 0).comp mg.snd)
  have hs : ∀ n, Measurable (fun w => path T r (U w) (D w) (S w) n) := by
    intro n
    induction n with
    | zero => exact ms
    | succ n ih =>
      simp only [path,move]
      apply Measurable.prod_mk
      · exact ((arr _ ih).sub ((measurable_pi_apply n).comp md)).max measurable_const
      · apply measurable_pi_lambda
        intro i
        by_cases h : i.val < L
        · simp only [shift,dif_pos h]
          exact (measurable_pi_apply _).comp ih.snd
        · simp only [shift,dif_neg h]
          exact ord _ ih n
  exact (hs t).prod_mk ((arr _ (hs t)).prod_mk (ord _ (hs t) t))

-- Factor the product at the order epoch. The first component contains the
-- root, the seeds and earlier demands. The second contains every future demand.
def splice (t : ℕ) (d e : ℕ → ℝ) (k : ℕ) := if k < t then d k else e (k-t)
theorem information (ms : Measurable S) (mu : Measurable U) (md : Measurable D)
    (P : Measure Ω) (Q : Measure (ℕ → ℝ)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (t : ℕ) (A : Set (State L × ℝ × ℝ)) (B : Set (ℕ → ℝ)) (ha : MeasurableSet A) :
    let observed := fun z : Ω × (ℕ → ℝ) =>
      record T r S U (fun w => splice t (D w) z.2) z.1 t
    MeasurableSet (observed ⁻¹' A) ∧
    (P.prod Q) {z | observed z ∈ A ∧ z.2 ∈ B} =
      (P.prod Q) (observed ⁻¹' A) * (P.prod Q) {z | z.2 ∈ B} := by
  intro observed
  let C := (fun w => record T r S U D w t) ⁻¹' A
  have he (z : Ω × (ℕ → ℝ)) : observed z = record T r S U D z.1 t := by
    have hx := nonanticipating T r (U z.1) (splice t (D z.1) z.2) (S z.1)
      (U z.1) (D z.1) t (fun k hk => if_pos hk) (fun _ _ => rfl)
    simp only [observed,record,hx]
  have h1 : observed ⁻¹' A = C ×ˢ univ := by
    ext z; simp [C,he]
  have h2 : {z | observed z ∈ A ∧ z.2 ∈ B} = C ×ˢ B := by
    ext z; simp [C,he]
  have h3 : {z : Ω × (ℕ → ℝ) | z.2 ∈ B} = univ ×ˢ B := by
    ext z; simp
  rw [h1,h2,h3]
  refine ⟨((measurable_record T r S U D ms mu md t) ha).prod MeasurableSet.univ,?_⟩
  simp [Measure.prod_prod]

-- Printed subscript 0 and the first operational state are different slots.
def printed (z : State L) := z.1 = 0 ∧ ∀ i, z.2 i = 0
theorem independentSlots :
    printed (L:=0) 0 ∧ Search490.root 10 0 ∧ Search490.root 0 0 ∧
    ∀ d e f a b, 0 ≤ a → 0 ≤ b →
      Search490.bill 0 0 0 (Search490.demand d) (Search490.demand e) (Search490.demand f) <
      Search490.bill 10 a b (Search490.demand d) (Search490.demand e) (Search490.demand f) := by
  refine ⟨⟨rfl,fun _ => rfl⟩,Search490.allowed.1,Search490.allowed.2.1,?_⟩
  intro d e f a b ha hb
  have h := Search490.separate d e f a b ha hb
  exact lt_of_le_of_lt h.1 (lt_of_lt_of_le (by norm_num) h.2.1)
#print axioms measurable_record
#print axioms information
#print axioms independentSlots
end
end Split490

namespace Ref25Root
open Search490 MeasureTheory
open scoped ENNReal
noncomputable section
-- T=2, L=1, h=c=1. The reference leaves the 0-to-1 transition unspecified.
def printedDomain (i0 x0 i1 x1 : ℝ) :=
  i0 = 0 ∧ x0 = 0 ∧ 0 ≤ i1 ∧ 0 ≤ x1
def forced (i1 x1 : ℝ) :=
  (∃ b : ℝ, 0 < b ∧ ∀ z, mass 0 2 z = mass 0 b z) → i1 = 0 ∧ x1 = 0
def D (v : Bool) : ℝ := if v then 2 else 0

theorem rootRestriction :
    (∀ z, mass 0 2 z < 1) ∧ ((0:ℝ)^3+2^3)/2 = 4 ∧
    printedDomain 0 0 10 0 ∧ ¬forced 10 0 ∧ forced 0 0 := by
  refine ⟨?_,by norm_num,⟨rfl,rfl,by norm_num,le_rfl⟩,?_,fun _ => ⟨rfl,rfl⟩⟩
  · intro z
    by_cases h : z = 0
    · norm_num [mass,h]
    by_cases k : z = 2 <;> norm_num [mass,h,k]
  · intro h
    have e := (h ⟨2,by norm_num,fun _ => rfl⟩).1
    norm_num at e
theorem bounds (d e f : Bool) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bill 0 0 0 (D d) (D e) (D f) ≤ 4 ∧
    10 ≤ bill 10 a b (D d) (D e) (D f) := by
  have dom (v : Bool) : 0 ≤ D v ∧ D v ≤ 2 := by cases v <;> norm_num [D]
  obtain ⟨hd,hd'⟩ := dom d
  obtain ⟨he,he'⟩ := dom e
  obtain ⟨hf,hf'⟩ := dom f
  constructor
  · simp [bill,charge,stock,max_eq_right (neg_nonpos.mpr hd),
      max_eq_right (neg_nonpos.mpr he),max_eq_right (neg_nonpos.mpr hf),
      max_eq_left he,max_eq_left hf]
    <;> linarith
  · have e1 : 0 ≤ 10 - D d := by linarith
    have e2 : 0 ≤ 10 - D d + a - D e := by linarith
    have e3 : 0 ≤ 10 - D d + a - D e + b - D f := by linarith
    simp only [bill,charge,stock,add_zero,max_eq_left e1,max_eq_left e2,max_eq_left e3,
      max_eq_right (neg_nonpos.mpr e2),max_eq_right (neg_nonpos.mpr e3)]
    linarith
theorem costGap {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d e f : Ω → Bool) (a b : Ω → ℝ) (ha : ∀ w, 0 ≤ a w) (hb : ∀ w, 0 ≤ b w) :
    (∫⁻ w, ENNReal.ofReal (bill 0 0 0 (D (d w)) (D (e w)) (D (f w))) ∂P) ≤
      ENNReal.ofReal 4 ∧
    ENNReal.ofReal 10 ≤
      (∫⁻ w, ENNReal.ofReal (bill 10 (a w) (b w) (D (d w)) (D (e w)) (D (f w))) ∂P) := by
  constructor
  · calc
      _ ≤ ∫⁻ _w, ENNReal.ofReal 4 ∂P := lintegral_mono fun w =>
        ENNReal.ofReal_le_ofReal (bounds _ _ _ (a w) (b w) (ha w) (hb w)).1
      _ = _ := by simp
  · calc
      _ = ∫⁻ _w, ENNReal.ofReal 10 ∂P := by simp
      _ ≤ _ := lintegral_mono fun w =>
        ENNReal.ofReal_le_ofReal (bounds _ _ _ (a w) (b w) (ha w) (hb w)).2
#print axioms rootRestriction
#print axioms bounds
#print axioms costGap
end
end Ref25Root
