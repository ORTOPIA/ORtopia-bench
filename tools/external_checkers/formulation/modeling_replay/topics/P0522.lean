import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Lebesgue
open Set
noncomputable section
namespace Pricing24
-- Candidate introduces a scalar upper bound shared by every demand model.
def worst {C : Type} (r : C → ℝ) := sSup (Set.range r)
theorem epi {C : Type} [Nonempty C] (r : C → ℝ) (hr : ∀ i, r i ∈ Set.Icc 0 1) (z : ℝ) :
    (∀ i, r i ≤ z) ↔ worst r ≤ z := by
  have bounded : BddAbove (Set.range r) := ⟨1, by rintro _ ⟨i,rfl⟩; exact (hr i).2⟩
  constructor
  · intro h; apply csSup_le (Set.range_nonempty _) ; rintro _ ⟨i,rfl⟩; exact h i
  · intro h i; exact (le_csSup bounded (Set.mem_range_self i)).trans h
theorem tight {C : Type} [Nonempty C] (r : C → ℝ) (hr : ∀ i, r i ∈ Set.Icc 0 1) :
    IsLeast {z : ℝ | z ∈ Set.Icc 0 1 ∧ ∀ i, r i ≤ z} (worst r) := by
  have h := (epi r hr (worst r)).2 le_rfl
  let i : C := Classical.choice ‹Nonempty C›
  exact ⟨⟨⟨(hr i).1.trans (h i),(epi r hr 1).1 (fun j => (hr j).2)⟩,h⟩,fun _ hz => (epi r hr _).1 hz.2⟩
theorem ratio (J B z : ℝ) (hb : 0<B) : 1-J/B ≤ z ↔ (1-z)*B ≤ J := by
  have h : 1-J/B≤z ↔ 1-z≤J/B := by constructor <;> intro h <;> linarith
  exact h.trans (le_div_iff hb)
theorem countBound (a : ℕ) (x : ℝ) (hx : 0 ≤ x) : (a:ℝ) ≤ x ↔ a ≤ ⌊x⌋₊ :=
  (Nat.le_floor_iff hx).symm
-- These are lower bounds of the entire optimization problem, including cases without attainment.
theorem optimization {C P : Type} [Nonempty C] (ok : P → Prop) (r : P → C → ℝ)
    (hr : ∀ p i, r p i ∈ Set.Icc 0 1) (v : ℝ) :
    (∀ p, ok p → v ≤ worst (r p)) ↔
    ∀ p z, ok p → z ∈ Set.Icc 0 1 → (∀ i, r p i ≤ z) → v ≤ z := by
  constructor
  · intro H p z hp _ hz; exact (H p hp).trans ((epi _ (hr p) _).1 hz)
  · intro H p hp
    have ht := tight _ (hr p)
    exact H p _ hp ht.1.1 ht.1.2
inductive Tree
  | leaf
  | stop (zero : Tree)
  | ordinary (a : Bool) (zero sold : Tree)
deriving Inhabited
structure Market where
  price : Bool → ℝ
  batch : ℕ → ℝ
  chance : Bool → ℕ → Bool → ℝ
  benchmark : Bool → ℝ
def legal (m : Market) : Tree → ℕ → ℕ → ℝ → Prop
  | .leaf, _, left, s => left=0 ∨ s=0
  | .stop u, k, left, s => 0<left ∧ 0<s ∧ legal m u (k+1) (left-1) s
  | .ordinary _ u v, k, left, s => 0<left ∧ 0<s ∧ legal m u (k+1) (left-1) s ∧
      legal m v (k+1) (left-1) (s-min s (m.batch k))
-- Curve index i is fixed even after observing sales. Both branches retain their own continuation.
def cash (m : Market) (i : Bool) : Tree → ℕ → ℝ → ℝ
  | .leaf, _, _ => 0
  | .stop u, k, s => cash m i u (k+1) s
  | .ordinary a u v, k, s => (1-m.chance i k a)*cash m i u (k+1) s +
     m.chance i k a*(m.price a*min s (m.batch k)+cash m i v (k+1) (s-min s (m.batch k)))
def branchCash (m : Market) (i : Bool) : Tree → ℕ → ℝ → ℝ
  | .leaf, _, _ => 0
  | .stop u, k,s => branchCash m i u (k+1) s
  | .ordinary a u v,k,s => m.chance i k a*m.price a*min s (m.batch k) +
     m.chance i k a*branchCash m i v (k+1) (s-min s (m.batch k)) +
     (1-m.chance i k a)*branchCash m i u (k+1) s
theorem branchIdentity (m : Market) (i : Bool) (u : Tree) (k : ℕ) (s : ℝ) :
    branchCash m i u k s = cash m i u k s := by
  induction u generalizing k s with
  | leaf => rfl
  | stop u ih => exact ih _ _
  | ordinary a u v hu hv => simp only [cash,branchCash,hu,hv]; ring
def treeRegret (m : Market) (u : Tree) (s : ℝ) :=
  max (1-cash m false u 0 s/m.benchmark false) (1-cash m true u 0 s/m.benchmark true)
theorem finiteEpi (m : Market) (hb : ∀ i, 0<m.benchmark i) (u : Tree) (s z : ℝ) :
    treeRegret m u s ≤ z ↔ ∀ i, (1-z)*m.benchmark i ≤ cash m i u 0 s := by
  rw [treeRegret,max_le_iff,ratio _ _ _ (hb false),ratio _ _ _ (hb true)]; constructor
  · rintro ⟨a,b⟩ i; cases i <;> assumption
  · intro h; exact ⟨h false,h true⟩
theorem capped (rate M dt : ℝ) (hm : 0 ≤ M) (hd : 0<dt) (hr : rate ≤ M) :
    min 1 (rate*dt/(1+(⌊M*dt⌋₊:ℝ))) = rate*dt/(1+(⌊M*dt⌋₊:ℝ)) := by
  have hp : 0 < (1+(⌊M*dt⌋₊:ℝ)) := by positivity
  apply min_eq_right
  rw [div_le_iff hp,one_mul]
  have F := Nat.lt_floor_add_one (M*dt)
  linarith [mul_le_mul_of_nonneg_right hr hd.le]
-- Frozen small_01. These two fully specified four-epoch policies distinguish the missing output.
def released : Market where
 price := fun a => if a then 10 else 6
 batch := fun k => if k=0 then 423 else if k=1 then 507 else if k=2 then 518 else 454
 chance := fun i k a =>
   let p : ℝ := if a then 10 else 6
   let rate : ℝ := if i then max 0 (1200-100*p) else max 0 (1600-80*p)
   let delta : ℝ := if k=0 then 2/9 else if k=1 then 4/15 else if k=2 then 49/180 else 43/180
   rate*delta/(if k=0 then 423 else if k=1 then 507 else if k=2 then 518 else 454)
 benchmark := fun i => if i then 3600 else 8000
def tail : Tree := .stop (.stop (.stop .leaf))
def off : Tree := .stop tail
def quote : Tree := .ordinary false tail tail
theorem missingFinite :
    legal released off 0 4 800 ∧ legal released quote 0 4 800 ∧
    treeRegret released off 800 = 1 ∧ treeRegret released quote 800 = 61/75 := by
  norm_num [released,legal,off,quote,tail,treeRegret,cash,min_def,max_def]
-- Essential infimum on a common uncertainty space of deterministic policy values. No prior on policies.
theorem essentialLower {Ω P : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [Nonempty P]
    (v : P → ℝ) (bounded : BddBelow (Set.range v)) (X : Ω → ℝ) :
    (∀ p, ∀ᵐ w ∂μ, X w ≤ v p) ↔ ∀ᵐ w ∂μ, X w ≤ sInf (Set.range v) := by
  constructor
  · intro h
    have test (q : ℚ) : ∀ᵐ w ∂μ, sInf (Set.range v) < (q:ℝ) → X w ≤ q := by
      by_cases e : sInf (Set.range v) < (q:ℝ)
      · obtain ⟨_,⟨p,rfl⟩,he⟩ := exists_lt_of_csInf_lt (Set.range_nonempty v) e
        filter_upwards [h p] with w hw
        exact fun _ => hw.trans he.le
      · exact Filter.eventually_of_forall (fun _ hq => (e hq).elim)
    filter_upwards [MeasureTheory.ae_all_iff.mpr test] with w hw
    by_contra H
    obtain ⟨q,hq,hx⟩ := exists_rat_btwn (lt_of_not_ge H)
    exact (not_le_of_lt hx) (hw q hq)
  · intro h p
    filter_upwards [h] with w hw
    exact hw.trans (csInf_le bounded (Set.mem_range_self p))
-- A path of cumulative demand is obtained by counting the arrival thresholds crossed
-- by cumulative intensity. Its j-th arrival time is the inverse crossing used in the submission.
theorem clockCrossing {A : Type} [LinearOrder A] (clock : A → ℝ) (threshold : ℝ) (t : A) :
    IsLeast {s | threshold ≤ clock s} t ↔ threshold ≤ clock t ∧ ∀ s<t, clock s < threshold := by
  constructor
  · rintro ⟨ht,hl⟩
    exact ⟨ht,fun s hs => lt_of_not_ge (fun le => (not_le_of_lt hs) (hl le))⟩
  · rintro ⟨ht,h⟩
    exact ⟨ht,fun s hs => le_of_not_gt (fun he => (not_le_of_lt (h s he)) hs)⟩
-- The literal global iff in f_demand_class ends before f_shutoff.
def listed (d : ℝ → ℝ) (inv : ℝ → ℝ) :=
  (∀ p, 0 ≤ d p) ∧ Antitone d ∧ (∀ p ∈ Set.Icc (1:ℝ) 2, d p ≤ 4) ∧
  (∀ p ∈ Set.Icc (1:ℝ) 2, ∀ q ∈ Set.Icc (1:ℝ) 2, |d p-d q| ≤ |p-q|) ∧
  (∀ l ∈ Set.Icc (d 2) (d 1), ∀ k ∈ Set.Icc (d 2) (d 1), |inv l-inv k| ≤ |l-k|) ∧
  (∃ p ∈ Set.Icc (1:ℝ) 2, 1 ≤ p*d p)
def flat (p : ℝ) := max 1 (4-p)
def trueDemand (p : ℝ) := max 0 (3-p)
theorem simpleListed (a f : ℝ) (ha : 3 ≤ a) (h4 : a ≤ 4) (hn : 0 ≤ f) (hf : f ≤ a-2) :
    listed (fun p => max f (a-p)) (fun l => a-l) := by
  have regularValue (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) 2) : max f (a-x) = a-x := max_eq_right (by linarith [hx.2])
  refine ⟨fun x => hn.trans (le_max_left _ _),fun x y h => max_le_max_left f (by linarith),?_,?_,?_,?_⟩
  · intro p hp; dsimp only; rw [regularValue p hp]; linarith [hp.1]
  · intro p hp q hq; dsimp only; rw [regularValue p hp,regularValue q hq]; rw [show a-p-(a-q)= -(p-q) by ring,abs_neg]
  · intro l _ k _; rw [show a-l-(a-k)= -(l-k) by ring,abs_neg]
  · refine ⟨1,by norm_num,?_⟩; dsimp only; rw [regularValue 1 (by norm_num)]; linarith
theorem demandContradiction :
    listed flat (fun l => 4-l) ∧ flat 3 ≠ 0 ∧
    listed trueDemand (fun l => 3-l) ∧ trueDemand 3=0 ∧
    (∀ p ∈ Set.Icc (1:ℝ) 2, 3-trueDemand p=p) ∧
    (∀ x y a : ℝ, 0 ≤ a → a ≤ 1 →
      a*(x*(3-x))+(1-a)*(y*(3-y)) ≤ (a*x+(1-a)*y)*(3-(a*x+(1-a)*y))) := by
  refine ⟨simpleListed 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),by norm_num [flat],
    simpleListed 3 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),by norm_num [trueDemand],?_,?_⟩
  · intro p hp
    rw [trueDemand,max_eq_right (by linarith [hp.2] : (0:ℝ) ≤ 3-p)]; ring
  · intro x y a h0 h1
    nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (x-y))]
theorem inconsistentClass : ¬∃ L : Set (ℝ → ℝ), (∀ d inv, listed d inv → d ∈ L) ∧ (∀ d ∈ L, d 3=0) := by
  rintro ⟨L,members,shutoff⟩
  exact demandContradiction.2.1 (shutoff flat (members _ _ demandContradiction.1))
#print axioms demandContradiction
#print axioms inconsistentClass
#print axioms essentialLower
#print axioms clockCrossing
#print axioms optimization
#print axioms tight
#print axioms countBound
#print axioms branchIdentity
#print axioms finiteEpi
#print axioms capped
#print axioms missingFinite
end Pricing24
end
