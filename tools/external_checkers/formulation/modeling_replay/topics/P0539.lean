import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Pi
open scoped BigOperators
namespace DecPomdp
noncomputable section
variable {m : ℕ} {A Z : Fin m → Type} {S : Type} [Fintype S] [DecidableEq S]
variable [∀ i, Fintype (Z i)]

abbrev Action (A : Fin m → Type) := (i : Fin m) → A i
abbrev Obs (Z : Fin m → Type) := (i : Fin m) → Z i
abbrev Policy (A Z : Fin m → Type) := (i : Fin m) → List (Z i) → A i
abbrev ShortPolicy (A Z : Fin m → Type) (T : ℕ) := (i : Fin m) → (h : List (Z i)) → h.length < T → A i

structure Tables (S : Type) (A Z : Fin m → Type) where
  P : S → Action A → S → ℝ
  O : S → Action A → S → Obs Z → ℝ
  R : S → Action A → S → ℝ

def Law (d : Tables S A Z) : Prop :=
  (∀ s a n, 0 ≤ d.P s a n) ∧ (∀ s a, ∑ n, d.P s a n = 1) ∧
  (∀ s a n o, 0 ≤ d.O s a n o ∧ d.O s a n o ≤ 1) ∧ (∀ s a n, ∑ o, d.O s a n o = 1)

-- Internally store newest observation first. Local actions read only their own chronological observations.
def act (π : Policy A Z) (h : List (Obs Z)) : Action A :=
  fun i => π i (h.reverse.map fun o => o i)
def initial (s n : S) : ℝ := if n = s then 1 else 0
def step (d : Tables S A Z) (π : Policy A Z) (h : List (Obs Z)) (o : Obs Z)
    (w : S → ℝ) (n : S) : ℝ := ∑ q, w q * d.P q (act π h) n * d.O q (act π h) n o

def mass (d : Tables S A Z) (π : Policy A Z) (s : S) : List (Obs Z) → S → ℝ
  | [], n => initial s n
  | o :: h, n => step d π h o (mass d π s h) n

def boundedMass (d : Tables S A Z) (π : Policy A Z) (s : S) (hd : Law d)
    (h : List (Obs Z)) : (∀ n, 0 ≤ mass d π s h n) ∧ (∑ n, mass d π s h n) ≤ 1 := by
  classical
  induction h with
  | nil =>
    simp [mass, initial, apply_ite]
  | cons o h ih =>
    constructor
    · intro n
      exact Finset.sum_nonneg (fun q _ => mul_nonneg (mul_nonneg (ih.1 q) (hd.1 _ _ _)) (hd.2.2.1 _ _ _ _).1)
    · change (∑ n, ∑ q, mass d π s h q * d.P q (act π h) n * d.O q (act π h) n o) ≤ 1
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ q, ∑ n, mass d π s h q * d.P q (act π h) n := by
          apply Finset.sum_le_sum
          intro q _
          apply Finset.sum_le_sum
          intro n _
          exact mul_le_of_le_one_right (mul_nonneg (ih.1 _) (hd.1 _ _ _)) (hd.2.2.1 _ _ _ _).2
        _ = ∑ q, mass d π s h q := by simp_rw [← Finset.mul_sum, hd.2.1, mul_one]
        _ ≤ 1 := ih.2

def admissibleAux (d : Tables S A Z) (π : Policy A Z) (s : S) (T : ℕ)
    (w : List (Obs Z) → S → ℝ) : Prop :=
  (∀ q, w [] q = initial s q) ∧
  (∀ h o n, h.length < T → w (o::h) n = step d π h o (w h) n) ∧
  (∀ h n, h.length ≤ T → 0 ≤ w h n ∧ w h n ≤ 1)

theorem makeAux (d : Tables S A Z) (π : Policy A Z) (s : S) (T : ℕ) (hd : Law d) :
    admissibleAux d π s T (mass d π s) := by
  refine ⟨fun _ => rfl, fun _ _ _ _ => rfl, ?_⟩
  intro h n _
  have b := boundedMass d π s hd h
  exact ⟨b.1 _, le_trans (Finset.single_le_sum (fun q _ => b.1 q) (Finset.mem_univ n)) b.2⟩

theorem forced (d : Tables S A Z) (π : Policy A Z) (s : S) {T : ℕ}
    {w : List (Obs Z) → S → ℝ} (hw : admissibleAux d π s T w)
    (h : List (Obs Z)) (ht : h.length ≤ T) : w h = mass d π s h := by
  induction h with
  | nil => exact funext hw.1
  | cons o h ih =>
    have hlt : h.length < T := Nat.lt_of_succ_le ht
    funext n
    rw [hw.2.1 h o n hlt, ih (Nat.le_of_lt hlt)]
    rfl

def total (d : Tables S A Z) (π : Policy A Z) (T : ℕ) (w : List (Obs Z) → S → ℝ) : ℝ :=
  ∑ t in Finset.range T, ∑ h : Fin t → Obs Z, ∑ q, ∑ n,
    w (List.ofFn h).reverse q * d.P q (act π (List.ofFn h).reverse) n * d.R q (act π (List.ofFn h).reverse) n

theorem whole (d : Tables S A Z) (π : Policy A Z) (s : S) (T : ℕ) (v : ℝ) (hd : Law d) :
    (∃ w, admissibleAux d π s T w ∧ total d π T w = v) ↔ total d π T (mass d π s) = v := by
  constructor
  · rintro ⟨w, hw, hv⟩
    rw [← hv]
    unfold total
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro h _
    have hl : (List.ofFn h).reverse.length ≤ T := by simpa using (Nat.le_of_lt (Finset.mem_range.mp ht))
    rw [forced d π s hw _ hl]
  · intro h
    exact ⟨_, makeAux d π s T hd, h⟩

def extend {T : ℕ} (ht : 0 < T) (π : ShortPolicy A Z T) : Policy A Z :=
  fun i h => if hlen : h.length < T then π i h hlen else π i [] ht

theorem extend_on_used_history {T : ℕ} (ht : 0 < T) (π : ShortPolicy A Z T)
    (i) (h) (hlen : h.length < T) : extend ht π i h = π i h hlen := by simp [extend, hlen]

theorem sameMass {T : ℕ} (d : Tables S A Z) (p p' : Policy A Z) (s : S)
    (same : ∀ i h, h.length < T → p i h = p' i h) (h : List (Obs Z)) (hl : h.length ≤ T) :
    mass d p s h = mass d p' s h := by
  induction h with
  | nil => rfl
  | cons o h ih =>
    have ht := Nat.lt_of_succ_le hl
    have ha : act p h = act p' h := by
      funext i
      apply same
      simpa using ht
    funext n
    simp only [mass, step, ha, ih ht.le]

theorem sameValue {T : ℕ} (d : Tables S A Z) (p p' : Policy A Z) (s : S)
    (same : ∀ i h, h.length < T → p i h = p' i h) :
    total d p T (mass d p s) = total d p' T (mass d p' s) := by
  unfold total
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro h _
  have hl : (List.ofFn h).reverse.length < T := by simpa using (Finset.mem_range.mp ht)
  have ha : act p (List.ofFn h).reverse = act p' (List.ofFn h).reverse := by
    funext i
    apply same
    simpa using (Finset.mem_range.mp ht)
  rw [sameMass d p p' s same _ hl.le, ha]

#print axioms whole
#print axioms extend_on_used_history
#print axioms sameValue
end
end DecPomdp



/-! P0539. Reference: the all-equal-length-history sum in §4 of the frozen reference.
Gemini and Harness: a base/step specification of the occupancy table followed by
a sum over time strata. Indices are arbitrary finite cardinalities including empty
local alphabets, and all probabilities and rewards are exact rationals. -/
namespace P0539
open scoped BigOperators
noncomputable section
variable {m n : ℕ} {ac oc : Fin m → ℕ}
abbrev Actions (ac : Fin m → ℕ) := (i : Fin m) → Fin (ac i)
abbrev Word (oc : Fin m → ℕ) (t : ℕ) := (i : Fin m) → Fin t → Fin (oc i)
abbrev Plan (ac oc : Fin m → ℕ) := (i : Fin m) → (t : ℕ) → (Fin t → Fin (oc i)) → Fin (ac i)
abbrev Mass (n : ℕ) (oc : Fin m → ℕ) := Fin n → (t : ℕ) → Word oc t → Fin n → ℝ

structure Data (n : ℕ) (ac oc : Fin m → ℕ) where
  horizon : ℕ
  initial : Fin n
  P : Fin n → Actions ac → Fin n → ℝ
  R : Fin n → Actions ac → Fin n → ℝ
  O : Fin n → Actions ac → Fin n → Actions oc → ℝ

def Legal (d : Data n ac oc) : Prop :=
  2 ≤ m ∧ 0 < d.horizon ∧ d.horizon < n ∧
  (∀ q a r, 0 ≤ d.P q a r ∧ d.P q a r ≤ 1) ∧
  (∀ q a, ∑ r, d.P q a r = 1) ∧
  (∀ q a r o, 0 ≤ d.O q a r o ∧ d.O q a r o ≤ 1) ∧
  (∀ q a r, ∑ o, d.O q a r o = 1)

def action (p : Plan ac oc) {t} (h : Word oc t) : Actions ac := fun i => p i t (h i)
def prev {t} (w : Word oc (t+1)) : Word oc t := fun i k => w i k.castSucc
def lastObs {t} (w : Word oc (t+1)) : Actions oc := fun i => w i (Fin.last t)

def refMass (d : Data n ac oc) (p : Plan ac oc) (s : Fin n) :
    (t : ℕ) → Word oc t → Fin n → ℝ
  | 0, _, r => if r = s then 1 else 0
  | t+1, w, r =>
    ∑ q, refMass d p s t (prev w) q * d.P q (action p (prev w)) r *
      d.O q (action p (prev w)) r (lastObs w)

def stage (d : Data n ac oc) (p : Plan ac oc) (mass : Mass n oc) (s : Fin n)
    (t : ℕ) (w : Word oc t) : ℝ :=
  ∑ q, ∑ r, mass s t w q * d.P q (action p w) r * d.R q (action p w) r

def refValue (d : Data n ac oc) (p : Plan ac oc) (s : Fin n) : ℝ :=
  ∑ x ∈ (Finset.range d.horizon).sigma (fun t => (Finset.univ : Finset (Word oc t))),
    stage d p (refMass d p) s x.1 x.2

/-- Each published candidate supplies a recursively constrained auxiliary table.
Gemini constrains every time; Harness uses times through the terminal observation. -/
def Rows (d : Data n ac oc) (p : Plan ac oc) (bound : Option ℕ) (maux : Mass n oc) : Prop :=
  (∀ s w r, maux s 0 w r = if r = s then 1 else 0) ∧
  ∀ t, (∀ b ∈ bound, t < b) → ∀ s (w : Word oc (t+1)) r,
    maux s (t+1) w r = ∑ q, maux s t (prev w) q * d.P q (action p (prev w)) r *
      d.O q (action p (prev w)) r (lastObs w)

def candidateValue (d : Data n ac oc) (p : Plan ac oc) (maux : Mass n oc) (s : Fin n) : ℝ :=
  ∑ t ∈ Finset.range d.horizon, ∑ w : Word oc t, ∑ q, ∑ r,
    maux s t w q * d.P q (action p w) r * d.R q (action p w) r

theorem rowsExist (d : Data n ac oc) (p : Plan ac oc) (b : Option ℕ) :
    Rows d p b (refMass d p) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem rowsUnique (d : Data n ac oc) (p : Plan ac oc) {b : Option ℕ} {M : Mass n oc}
    (hr : Rows d p b M) (t : ℕ) (bt : ∀ k ∈ b, t ≤ k) :
    ∀ s w r, M s t w r = refMass d p s t w r := by
  induction t with
  | zero => exact hr.1
  | succ t ih =>
    intro s w r
    rw [hr.2 t (fun k hk => bt k hk)]
    simp only [refMass, ih (fun k hk => Nat.le_trans (Nat.le_succ _) (bt k hk))]

theorem valueOfRows (d : Data n ac oc) (p : Plan ac oc) {b : Option ℕ} {M : Mass n oc}
    (h : Rows d p b M) (covers : ∀ k ∈ b, d.horizon ≤ k) (s : Fin n) :
    candidateValue d p M s = refValue d p s := by
  classical
  unfold candidateValue refValue
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro t ht
  have eq := rowsUnique d p h t (fun k hk => (Finset.mem_range.mp ht).le.trans (covers k hk))
  simp only [stage, eq]

/-- All masses computed by the recursion lie in the candidates' stated range,
including on unreachable histories and probability-zero transitions. -/
theorem refMassBounds (d : Data n ac oc) (hd : Legal d) (p : Plan ac oc) (s : Fin n)
    (t : ℕ) (w : Word oc t) :
    (∀ r, 0 ≤ refMass d p s t w r) ∧ (∑ r, refMass d p s t w r) ≤ 1 := by
  classical
  rcases hd with ⟨_, _, _, hP, hPN, hO, _⟩
  induction t with
  | zero =>
    constructor
    · intro r
      simp only [refMass]
      split <;> norm_num
    · simp [refMass]
  | succ t ih =>
    obtain ⟨hpos, hsum⟩ := ih (prev w)
    let a := action p (prev w)
    constructor
    · intro r
      apply Finset.sum_nonneg
      intro q _
      exact mul_nonneg (mul_nonneg (hpos q) (hP _ _ _).1) (hO _ _ _ _).1
    · simp only [refMass]
      rw [Finset.sum_comm]
      apply le_trans _ hsum
      apply Finset.sum_le_sum
      intro q _
      calc
        _ ≤ ∑ r, refMass d p s t (prev w) q * d.P q a r := by
          apply Finset.sum_le_sum
          intro r _
          exact mul_le_of_le_one_right (mul_nonneg (hpos _) (hP _ _ _).1) (hO _ _ _ _).2
        _ = _ := by rw [← Finset.mul_sum, hPN, mul_one]

def Bounded (M : Mass n oc) : Prop := ∀ s t w r, 0 ≤ M s t w r ∧ M s t w r ≤ 1

theorem refBounded (d : Data n ac oc) (hd : Legal d) (p : Plan ac oc) :
    Bounded (refMass d p) := by
  intro s t w r
  obtain ⟨hpos, hsum⟩ := refMassBounds d hd p s t w
  exact ⟨hpos r, (Finset.single_le_sum (fun i _ => hpos i) (Finset.mem_univ r)).trans hsum⟩

/-- The two candidate presentations return precisely the reference plan-value pairs.
The plan is the full family of decentralized functions (including zero-probability
histories). An auxiliary table is existentially projected. -/
def ReferenceAttains (d : Data n ac oc) (p : Plan ac oc) (v : ℝ) : Prop :=
  Legal d ∧ refValue d p d.initial = v

def CandidateAttains (d : Data n ac oc) (p : Plan ac oc) (v : ℝ) (bound : Option ℕ) : Prop :=
  Legal d ∧ ∃ M : Mass n oc, Bounded M ∧ Rows d p bound M ∧ candidateValue d p M d.initial = v

theorem attainsIff (d : Data n ac oc) (p : Plan ac oc) (v : ℝ) (b : Option ℕ)
    (covers : ∀ k ∈ b, d.horizon ≤ k) :
    CandidateAttains d p v b ↔ ReferenceAttains d p v := by
  constructor
  · rintro ⟨hd, M, _, hr, hv⟩
    exact ⟨hd, (valueOfRows d p hr covers _).symm.trans hv⟩
  · rintro ⟨hd, hv⟩
    exact ⟨hd, refMass d p, refBounded d hd p, rowsExist d p b,
      (valueOfRows d p (rowsExist d p b) covers _).trans hv⟩

theorem gemini (d : Data n ac oc) (p : Plan ac oc) (v : ℝ) :
    CandidateAttains d p v none ↔ ReferenceAttains d p v :=
  attainsIff _ _ _ _ (by simp)

theorem harness (d : Data n ac oc) (p : Plan ac oc) (v : ℝ) :
    CandidateAttains d p v (some d.horizon) ↔ ReferenceAttains d p v :=
  attainsIff _ _ _ _ (by simp)

/-- The explicit nonempty-action policy side condition in Harness follows even
if all observation alphabets are empty, because each agent has the empty word. -/
theorem actionsNonemptyFromPlan (p : Plan ac oc) (i : Fin m) : Nonempty (Fin (ac i)) :=
  ⟨p i 0 Fin.elim0⟩

abbrev PrefixPlan (ac oc : Fin m → ℕ) (T : ℕ) :=
  (i : Fin m) → (t : ℕ) → t < T → (Fin t → Fin (oc i)) → Fin (ac i)

def truncate (p : Plan ac oc) (T : ℕ) : PrefixPlan ac oc T := fun i t _ h => p i t h

/-- An existing truncated policy supplies its own default action at the empty word.
No global nonempty-action hypothesis is needed. -/
def extend {T : ℕ} (hT : 0 < T) (x : PrefixPlan ac oc T) : Plan ac oc :=
  fun i t h => if ht : t < T then x i t ht h else x i 0 hT Fin.elim0

theorem extendTruncate {T : ℕ} (hT : 0 < T) (x : PrefixPlan ac oc T) :
    truncate (extend hT x) T = x := by
  funext i t ht h
  simp [extend, truncate, ht]

theorem sameAction {p q : Plan ac oc} {T t : ℕ} (h : truncate p T = truncate q T)
    (ht : t < T) (w : Word oc t) : action p w = action q w := by
  funext i
  exact congrArg (fun x : PrefixPlan ac oc T => x i t ht (w i)) h

theorem sameMassBefore (d : Data n ac oc) {p q : Plan ac oc}
    (h : truncate p d.horizon = truncate q d.horizon) (t : ℕ) (ht : t ≤ d.horizon)
    (s : Fin n) (w : Word oc t) (r : Fin n) : refMass d p s t w r = refMass d q s t w r := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    simp only [refMass, sameAction h (show t < d.horizon from ht) (prev w),
      ih (Nat.le_trans (Nat.le_succ t) ht)]

theorem sameValueBefore (d : Data n ac oc) {p q : Plan ac oc}
    (h : truncate p d.horizon = truncate q d.horizon) (s : Fin n) : refValue d p s = refValue d q s := by
  classical
  simp only [refValue, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro t ht
  have lt := Finset.mem_range.mp ht
  apply Finset.sum_congr rfl
  intro w _
  simp only [stage, sameAction h lt w, sameMassBefore d h t lt.le]

/-- DeepSeek observes decisions through time T-1. Every complete business plan
whose restriction matches its finite table is an admissible realization of it. -/
def DeepSeekAttains (d : Data n ac oc) (p : Plan ac oc) (v : ℝ) : Prop :=
  ∃ hd : Legal d, ∃ x : PrefixPlan ac oc d.horizon, truncate p d.horizon = x ∧
    ∃ M, Bounded M ∧ Rows d (extend hd.2.1 x) (some d.horizon) M ∧
      candidateValue d (extend hd.2.1 x) M d.initial = v

theorem deepseek (d : Data n ac oc) (p : Plan ac oc) (v : ℝ) :
    DeepSeekAttains d p v ↔ ReferenceAttains d p v := by
  constructor
  · rintro ⟨hd,x,hx,M,_,hm,hv⟩
    have heq := hx.trans (extendTruncate hd.2.1 x).symm
    exact ⟨hd, (sameValueBefore d heq _).trans
      ((valueOfRows d _ hm (by simp) _).symm.trans hv)⟩
  · rintro ⟨hd,hv⟩
    let x := truncate p d.horizon
    let q := extend hd.2.1 x
    have heq : truncate q d.horizon = truncate p d.horizon := extendTruncate _ _
    refine ⟨hd,x,rfl,refMass d q,refBounded d hd q,rowsExist _ _ _,?_⟩
    exact (valueOfRows d q (rowsExist d q (some d.horizon)) (by simp) _).trans
      ((sameValueBefore d heq _).trans hv)

#print axioms deepseek
#print axioms gemini
#print axioms harness
end
end P0539
namespace P0539
noncomputable section
open scoped BigOperators
variable {m n : ℕ} {ac oc : Fin m → ℕ}

abbrev Bits (ac oc : Fin m → ℕ) := (i : Fin m) → (t : ℕ) →
  (Fin t → Fin (oc i)) → Fin (ac i) → ℕ

def ValidBits (x : Bits ac oc) (T : ℕ) : Prop :=
  ∀ i t, t < T → ∀ h, (∀ a, x i t h a = 0 ∨ x i t h a = 1) ∧ (∑ a, x i t h a) = 1

def Reads (p : Plan ac oc) (x : Bits ac oc) (T : ℕ) : Prop :=
  ∀ i t, t < T → ∀ h a, x i t h a = if a = p i t h then 1 else 0

theorem oneHot {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℕ)
    (bit : ∀ a, x a = 0 ∨ x a = 1) (total : ∑ a, x a = 1) :
    ∃ k : α, ∀ a, x a = if a = k then 1 else 0 := by
  classical
  let active := Finset.univ.filter (fun a => x a = 1)
  have h : ∑ a, x a = ∑ a ∈ active, (1 : ℕ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    rcases bit a with e | e <;> simp [e]
  have hc : active.card = 1 := by simpa using h.symm.trans total
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hc
  refine ⟨k,fun a => ?_⟩
  have member : x a = 1 ↔ a = k := by
    change _ ↔ _
    have : a ∈ active ↔ a = k := by rw [hk]; simp
    simpa [active] using this
  by_cases e : a = k
  · rw [if_pos e]; exact member.mpr e
  · simp [e]; exact (bit a).resolve_right (fun h => e (member.mp h))

theorem decodeBits (x : Bits ac oc) (T : ℕ) (pos : 0 < T) (valid : ValidBits x T) :
    ∃ p : Plan ac oc, Reads p x T := by
  classical
  have ex := fun i t (ht : t < T) h => oneHot _ (valid i t ht h).1 (valid i t ht h).2
  let pre : PrefixPlan ac oc T := fun i t ht h => Classical.choose (ex i t ht h)
  refine ⟨extend pos pre, ?_⟩
  intro i t ht h a
  simpa [extend,ht,pre] using Classical.choose_spec (ex i t ht h) a

def bitsOf (p : Plan ac oc) : Bits ac oc := fun i t h a => if a = p i t h then 1 else 0

theorem encodes (p : Plan ac oc) (T : ℕ) :
    ValidBits (bitsOf p) T ∧ Reads p (bitsOf p) T := by
  refine ⟨?_,fun _ _ _ _ _ => rfl⟩
  intro i t _ h
  constructor
  · intro a; by_cases e : a = p i t h <;> simp [bitsOf,e]
  · simp [bitsOf]

def indicator (x : Bits ac oc) {t : ℕ} (w : Word oc t) (u : Actions ac) : ℝ :=
  ∏ i, (x i t (w i) (u i) : ℝ)

theorem indicatorDecodes {p : Plan ac oc} {x : Bits ac oc} {T t : ℕ}
    (reads : Reads p x T) (ht : t < T) (w : Word oc t) (u : Actions ac) :
    indicator x w u = if u = action p w then 1 else 0 := by
  classical
  by_cases eq : u = action p w
  · subst u; simp [indicator,reads _ _ ht,action]
  · simp only [if_neg eq,indicator]
    obtain ⟨i,ne⟩ : ∃ i, u i ≠ p i t (w i) := by
      by_contra! all; exact eq (funext all)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [reads i t ht, ne]

/-- Incidence matrices on the canonical tagged indices. This identity reduces
the explicit history and action lookups of Codex. -/
theorem codexLookup {L A : Type*} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]
    (l : L) (a : A) (x : L → A → ℝ) :
    (∑ k, ∑ b, if k = l ∧ b = a then x k b else 0) = x l a := by
  classical
  simp [ite_and]

/-- GPT's product over all local histories leaves one nontrivial term
per agent; off-owner action entries are zero. The sum of component indicators
within such a history selects the one action from that agent. -/
theorem gptLookup {ι : Type*} [Fintype ι] (L A : ι → Type*)
    [∀ i, Fintype (L i)] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (L i)] [∀ i, DecidableEq (A i)]
    (proj : (i : ι) → L i) (comp : (i : ι) → A i) (x : (i : ι) → L i → A i → ℝ) :
    (∏ i, ∏ h : L i, if h = proj i then
        (∑ a : A i, if a = comp i then x i h a else 0) else 1) =
      ∏ i, x i (proj i) (comp i) := by classical simp

/-- Both predecessor encodings filter the ordered observation-word index
by unique predecessor and final observation. -/
theorem appendLookup {H O : Type*} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]
    (h : H) (o : O) (f : H → O → ℝ) :
    (∑ k, ∑ a, if k = h ∧ a = o then f k a else 0) = f h o := codexLookup h o f

def xRows (d : Data n ac oc) (x : Bits ac oc) (M : Mass n oc) : Prop :=
  (∀ s w r, M s 0 w r = if r = s then 1 else 0) ∧
    ∀ t, t < d.horizon → ∀ s (w : Word oc (t+1)) r,
      M s (t+1) w r = ∑ q, ∑ u : Actions ac,
        indicator x (prev w) u * (M s t (prev w) q * d.P q u r * d.O q u r (lastObs w))

def xValue (d : Data n ac oc) (x : Bits ac oc) (M : Mass n oc) (s : Fin n) : ℝ :=
  ∑ t ∈ Finset.range d.horizon, ∑ w : Word oc t, ∑ q, ∑ u : Actions ac,
      indicator x w u * (∑ r, M s t w q * d.P q u r * d.R q u r)

theorem selectWeighted {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    (∑ u, (if u = a then (1 : ℝ) else 0) * f u) = f a := by
  classical simp [ite_mul]

theorem xRowsIff (d : Data n ac oc) {p : Plan ac oc} {x : Bits ac oc}
    (reads : Reads p x d.horizon) (M : Mass n oc) :
    xRows d x M ↔ Rows d p (some d.horizon) M := by
  simp only [xRows, Rows, Option.mem_some_iff, forall_eq']
  constructor <;> rintro ⟨base,step⟩ <;> refine ⟨base,?_⟩ <;> intro t ht s w r
  · simpa only [indicatorDecodes reads ht, selectWeighted] using step t ht s w r
  · simpa only [indicatorDecodes reads ht, selectWeighted] using step t ht s w r

theorem xValueEq (d : Data n ac oc) {p : Plan ac oc} {x : Bits ac oc}
    (reads : Reads p x d.horizon) (M : Mass n oc) (s : Fin n) :
    xValue d x M s = candidateValue d p M s := by
  unfold xValue candidateValue
  apply Finset.sum_congr rfl
  intro t ht
  simp only [indicatorDecodes reads (Finset.mem_range.mp ht), selectWeighted]

def BinaryAttains (d : Data n ac oc) (p : Plan ac oc) (v : ℝ) : Prop :=
  Legal d ∧ ∃ x : Bits ac oc, ValidBits x d.horizon ∧ Reads p x d.horizon ∧
    ∃ M, Bounded M ∧ xRows d x M ∧ xValue d x M d.initial = v

theorem binaryAttainsIff (d : Data n ac oc) (p : Plan ac oc) (v : ℝ) :
    BinaryAttains d p v ↔ ReferenceAttains d p v := by
  rw [← harness]
  constructor
  · rintro ⟨hd,x,_,hr,M,hb,hm,hv⟩
    exact ⟨hd,M,hb,(xRowsIff d hr M).mp hm,(xValueEq d hr M _).symm.trans hv⟩
  · rintro ⟨hd,M,hb,hm,hv⟩
    have e := encodes p d.horizon
    exact ⟨hd,bitsOf p,e.1,e.2,M,hb,(xRowsIff d e.2 M).mpr hm,(xValueEq d e.2 M _).trans hv⟩


/-- The raw table formulation has no policy in its signature. Its feasible
objective set is precisely the objective image over complete reference policies. -/
def RawAttains (d : Data n ac oc) (v : ℝ) : Prop :=
  Legal d ∧ ∃ x : Bits ac oc, ValidBits x d.horizon ∧
    ∃ M, xRows d x M ∧ xValue d x M d.initial = v

theorem rawIff (d : Data n ac oc) (v : ℝ) :
    RawAttains d v ↔ ∃ p : Plan ac oc, ReferenceAttains d p v := by
  constructor
  · rintro ⟨hd,x,bits,M,hm,hv⟩
    obtain ⟨p,reads⟩ := decodeBits x d.horizon hd.2.1 bits
    have hr := (xRowsIff d reads M).mp hm
    exact ⟨p,hd,(valueOfRows d p hr (by simp) _).symm.trans ((xValueEq d reads M _).symm.trans hv)⟩
  · rintro ⟨p,hp⟩
    obtain ⟨hd,x,bits,_,M,_,hm,hv⟩ := (binaryAttainsIff d p v).mpr hp
    exact ⟨hd,x,bits,M,hm,hv⟩

theorem threshold (d : Data n ac oc) (k : ℝ) :
    (∃ v, RawAttains d v ∧ k ≤ v) ↔ ∃ p, Legal d ∧ k ≤ refValue d p d.initial := by
  constructor
  · rintro ⟨v,h,hk⟩
    obtain ⟨p,hd,hv⟩ := (rawIff _ _).mp h
    exact ⟨p,hd,hv.symm ▸ hk⟩
  · rintro ⟨p,hd,hk⟩
    exact ⟨_,(rawIff _ _).mpr ⟨p,hd,rfl⟩,hk⟩

/-- The optional joint-observability flag is computed from the range of the
joint observation kernel, including zero-probability transition rows. -/
theorem obsSpecial (d : Data n ac oc) :
    (∀ o : Actions oc, ∀ r r' : Fin n,
      (∃ q u, d.O q u r o ≠ 0) → (∃ q u, d.O q u r' o ≠ 0) → r = r') ↔
    ∃ J : Actions oc → Fin n, ∀ q u r o, d.O q u r o ≠ 0 → J o = r := by
  classical
  constructor
  · intro unique
    let J (o : Actions oc) : Fin n :=
      if h : ∃ r : Fin n, ∃ q u, d.O q u r o ≠ 0 then Classical.choose h else d.initial
    use J
    intro q u r o h
    have ex : ∃ r : Fin n, ∃ q u, d.O q u r o ≠ 0 := ⟨r,q,u,h⟩
    simp only [J, dif_pos ex]
    exact unique o _ _ (Classical.choose_spec ex) ⟨q,u,h⟩
  · rintro ⟨J,hJ⟩ o r r' ⟨q,u,h⟩ ⟨q',u',h'⟩
    exact (hJ q u r o h).symm.trans (hJ q' u' r' o h')

#print axioms rawIff
#print axioms threshold
#print axioms obsSpecial

#print axioms decodeBits
#print axioms indicatorDecodes
#print axioms codexLookup
#print axioms gptLookup
#print axioms binaryAttainsIff
end
end P0539
