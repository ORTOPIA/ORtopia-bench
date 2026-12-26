import Mathlib.Probability.Distributions.Gaussian


import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
noncomputable section
namespace Search523
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- band, amount; allow coincident reset levels and equality at caps.
structure Band where
  q : ℝ
  Q : ℝ
  S : ℝ
  M : ℝ
  u : ℝ
  d : ℝ
  limits : 0 < q ∧ q ≤ Q ∧ Q < S ∧ S ≤ M ∧ q ≤ u ∧ S-Q ≤ d

structure Tape where
  t : ℕ → ℝ
  post : ℕ → ℝ
  impulse : ℕ → ℝ
def initial (b : Band) (x : ℝ) :=
  if x ≤ 0 then b.q-x else if x < b.S then 0 else b.Q-x
def pre (X : ℝ → ℝ) (a : Tape) (n : ℕ) (t : ℝ) :=
  a.post n + X t - X (a.t n)
def hits (b : Band) (X : ℝ → ℝ) (a : Tape) (n : ℕ) :=
  {t | a.t n < t ∧ (pre X a n t = 0 ∨ pre X a n t = b.S)}

-- trigger, reset: on the full-measure set of actual finite boundary hits.
def follows (b : Band) (X : ℝ → ℝ) (a : Tape) :=
  a.t 0 = 0 ∧ a.impulse 0 = initial b (X 0) ∧ a.post 0 = X 0 + a.impulse 0 ∧
  ∀ n, IsLeast (hits b X a n) (a.t (n+1)) ∧
    a.impulse (n+1) = (if pre X a n (a.t (n+1)) = 0 then b.q else -(b.S-b.Q)) ∧
    a.post (n+1) = pre X a n (a.t (n+1)) + a.impulse (n+1)

theorem unique (b : Band) (X : ℝ → ℝ) (a e : Tape)
    (ha : follows b X a) (he : follows b X e) : a = e := by
  have h : ∀ n, a.t n = e.t n ∧ a.impulse n = e.impulse n ∧ a.post n = e.post n := by
    intro n
    induction n with
    | zero =>
      have hi := ha.2.1.trans he.2.1.symm
      exact ⟨ha.1.trans he.1.symm,hi,by rw [ha.2.2.1,he.2.2.1,hi]⟩
    | succ n ih =>
      obtain ⟨ta,ia,pa⟩ := ha.2.2.2 n
      obtain ⟨te,ie,pe⟩ := he.2.2.2 n
      have hp : pre X a n = pre X e n := by
        funext t
        simp only [pre,ih.1,ih.2.2]
      have hs : hits b X a n = hits b X e n := by simp only [hits,hp,ih.1]
      rw [hs] at ta
      have ht := ta.unique te
      have hi : a.impulse (n+1) = e.impulse (n+1) := by rw [ia,ie,hp,ht]
      exact ⟨ht,hi,by rw [pa,pe,hp,hi,ht]⟩
  have ht := funext fun n => (h n).1
  have hi := funext fun n => (h n).2.1
  have hp := funext fun n => (h n).2.2
  cases a
  cases e
  simp only [Tape.mk.injEq]
  exact ⟨ht,hp,hi⟩

structure Cost where
  h : ℝ
  K : ℝ
  k : ℝ
  L : ℝ
  l : ℝ
  v : ℝ
  μ : ℝ

def fees (c : Cost) (x : ℝ) :=
  if 0 < x then c.K+c.k*x else if x < 0 then c.L-c.l*x else 0
def inventory (X : ℝ → ℝ) (a : Tape) (t : ℝ) :=
  X t + ∑' n, (if a.t n ≤ t then a.impulse n else 0)
def cumulative (c : Cost) (X : ℝ → ℝ) (a : Tape) (t : ℝ) :=
  (∫ s in Icc 0 t, c.h * inventory X a s) +
  ∑' n : ℕ, (if a.t (n+1) ≤ t then fees c (a.impulse (n+1)) else 0)

-- average: evaluate the random ratio inside the expectation, deterministic
-- horizon outside. No interchange of stopping-time expectation and division.
variable {Ω : Type} [MeasurableSpace Ω]
def averages (c : Cost) (P : Measure Ω) (X : Ω → ℝ → ℝ) (A : Ω → Tape) :=
  (limsup (fun n : ℕ => ∫ w, cumulative c (X w) (A w) ((A w).t (n+1)) /
    (A w).t (n+1) ∂P) atTop,
   limsup (fun t : ℝ => (∫ w, cumulative c (X w) (A w) t ∂P)/t) atTop)

theorem pathCost (b : Band) (c : Cost) (P : Measure Ω) (X : Ω → ℝ → ℝ)
    (A E : Ω → Tape) (ha : ∀ᵐ w ∂P, follows b (X w) (A w))
    (he : ∀ᵐ w ∂P, follows b (X w) (E w)) :
    averages c P X A = averages c P X E := by
  have h : ∀ᵐ w ∂P, A w = E w :=
    (ha.and he).mono (fun w hw => unique b (X w) _ _ hw.1 hw.2)
  unfold averages
  apply Prod.ext
  · dsimp only
    congr 1
    funext n
    exact integral_congr_ae (h.mono fun w hw => by simp only [hw])
  · dsimp only
    congr 1
    funext t
    congr 1
    exact integral_congr_ae (h.mono fun w hw => by simp only [hw])

-- drift / nodrift and rate vs equation (39). Here C,D can in particular
-- be the exponential differences in increments.
theorem nonzeroBranch (q Q S s C D h K k L l v μ : ℝ) :
    h*(((S^2-Q^2)*C-q^2*D)/(2*(s*C-q*D))-v/(2*μ)) +
    (K+k*q)*(μ*D/(s*C-q*D)) + (L+l*s)*(μ*C/(s*C-q*D)) =
    h*((S^2-Q^2)*C/(2*(s*C-q*D))-q^2*D/(2*(s*C-q*D))-v/(2*μ)) +
    ((L+l*s)*C+(K+k*q)*D)*μ/(s*C-q*D) := by ring

theorem zeroBranch (b : Band) (K k L l v : ℝ) :
    let s := b.S-b.Q
    let a := v/(2*b.S-s-b.q)
    (K+k*b.q)*(a/b.q)+(L+l*s)*(a/s) =
      ((K/b.q)+k)*v/(2*b.S-s-b.q)+((L/s)+l)*v/(2*b.S-s-b.q) := by
  dsimp
  obtain ⟨h0,h1,h2,_⟩ := b.limits
  have hq : b.q ≠ 0 := ne_of_gt h0
  have hs : b.S-b.Q ≠ 0 := by linarith
  have hd : 2*b.S-(b.S-b.Q)-b.q ≠ 0 := by linarith
  field_simp
  <;> ring
#print axioms unique
#print axioms pathCost
#print axioms nonzeroBranch
#print axioms zeroBranch
end Search523
end

noncomputable section
namespace Search523
open MeasureTheory Set Filter
variable {b : Band} {X : ℝ → ℝ} {a : Tape}

theorem jumpBounds (ha : follows b X a) (n : ℕ) :
    a.post (n+1) ∈ Icc b.q b.Q ∧ a.impulse (n+1) ∈ Icc (-b.d) b.u := by
  obtain ⟨h0,h1,h2,_,hu,hd⟩ := b.limits
  obtain ⟨h,i,p⟩ := ha.2.2.2 n
  rcases h.1.2 with h | h
  · rw [p,i,if_pos h,h,zero_add]
    exact ⟨⟨le_rfl,h1⟩,by constructor <;> linarith⟩
  · have hn : pre X a n (a.t (n+1)) ≠ 0 := by linarith
    rw [p,i,if_neg hn,h]
    constructor <;> constructor <;> linarith

-- A cluster of hits in finite time would contradict continuity of the input path.
theorem noExplosion (ha : follows b X a) (hc : ContinuousOn X (Ici 0)) :
    Tendsto a.t atTop atTop := by
  have hm : StrictMono a.t := strictMono_nat_of_lt_succ fun n => (ha.2.2.2 n).1.1.1
  have hn (n : ℕ) : 0 ≤ a.t n := ha.1 ▸ hm.monotone (Nat.zero_le n)
  by_cases he : BddAbove (Set.range a.t)
  · have hl := tendsto_atTop_ciSup hm.monotone he
    have hc' := hc _ (show (⨆ i, a.t i) ∈ Ici 0 from (hn 0).trans (le_ciSup he 0))
    have hx : Tendsto (fun n => X (a.t n)) atTop (nhds (X (⨆ i, a.t i))) :=
      hc'.tendsto.comp (tendsto_inf.mpr ⟨hl,tendsto_principal.mpr (eventually_of_forall hn)⟩)
    have hz : Tendsto (fun n => X (a.t (n+1)) - X (a.t n)) atTop (nhds 0) := by
      simpa only [Function.comp_def,sub_self] using ((hx.comp (tendsto_add_atTop_nat 1)).sub hx)
    have ev := hz.eventually (Ioo_mem_nhds (show -b.q < 0 by linarith [b.limits.1])
      (show 0 < b.S-b.Q by linarith [b.limits.2.2.1]))
    obtain ⟨n,ht,hh⟩ := ((eventually_ge_atTop 1).and ev).exists
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
    obtain ⟨lo,hi⟩ := (jumpBounds ha m).1
    obtain ⟨le,ge⟩ := hh
    rcases (ha.2.2.2 (m+1)).1.1.2 with h|h <;> unfold pre at h <;> exfalso <;> linarith
  · exact hm.monotone.tendsto_atTop_atTop (fun y => by
      by_contra! h
      exact he ⟨y,by rintro _ ⟨n,rfl⟩; exact (h n).le⟩)

theorem finiteInventory (ha : follows b X a) (hc : ContinuousOn X (Ici 0))
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ N, a.t N ≤ t ∧ t < a.t (N+1) ∧
       inventory X a t = X t + ∑ n in Finset.range (N+1), a.impulse n := by
  classical
  have hm : StrictMono a.t := strictMono_nat_of_lt_succ fun n => (ha.2.2.2 n).1.1.1
  have ex := ((noExplosion ha hc).eventually (eventually_gt_atTop t)).exists
  have hp := Nat.find_spec ex
  have hs : Nat.find ex ≠ 0 := by intro hz; rw [hz,ha.1] at hp; exact ht.not_lt hp
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero hs
  rw [h] at hp
  have hn : a.t n ≤ t := le_of_not_gt (Nat.find_min ex (by rw [h]; exact Nat.lt_succ_self n))
  refine ⟨n,hn,hp,?_⟩
  unfold inventory
  congr 1
  rw [tsum_eq_sum (s := Finset.range (n+1)) (fun k hk => if_neg (not_le.mpr
    (hp.trans_le (hm.monotone (le_of_not_gt (mt Finset.mem_range.mpr hk))))))]
  exact Finset.sum_congr rfl fun i hi => if_pos ((hm.monotone
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans hn)
#print axioms jumpBounds
#print axioms noExplosion
#print axioms finiteInventory
end Search523
end
noncomputable section
namespace Search523
open Set
def wellFormed (c : Cost) := 0 < c.h ∧ 0 < c.v ∧ 0 < c.K ∧ 0 < c.L ∧ 0 ≤ c.k ∧ 0 ≤ c.l
def grid (A : Set ℝ) (b : Band) := b.q ∈ A ∧ b.Q ∈ A ∧ b.S ∈ A
def slope (c : Cost) := -(2*c.μ/c.v)
def C (c : Cost) (b : Band) := Real.exp (slope c*b.q)-1
def D (c : Cost) (b : Band) := Real.exp (slope c*b.S)-Real.exp (slope c*b.Q)
def den (c : Cost) (b : Band) := (b.S-b.Q)*C c b - b.q*D c b

theorem sign (c : Cost) (b : Band) (hc : wellFormed c) (h : c.μ ≠ 0) : den c b < 0 := by
  let v := slope c
  obtain ⟨hq,hqQ,hQS,_⟩ := b.limits
  have hv : v ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) h) hc.2.1.ne')
  have hs : 0 < b.S-b.Q := by linarith
  have l : C c b < b.q * (v * Real.exp (v*b.q)) := by
    have e := mul_lt_mul_of_pos_right (Real.add_one_lt_exp
      (neg_ne_zero.mpr (mul_ne_zero hv hq.ne'))) (Real.exp_pos (v*b.q))
    rw [← Real.exp_add,show -(v*b.q) + v*b.q = 0 by ring,Real.exp_zero] at e
    change Real.exp (v*b.q)-1 < _
    linarith
  have r : (b.S-b.Q) * (v*Real.exp (v*b.Q)) < D c b := by
    have e := mul_lt_mul_of_pos_right (Real.add_one_lt_exp
      (mul_ne_zero hv hs.ne')) (Real.exp_pos (v*b.Q))
    rw [← Real.exp_add,show v*(b.S-b.Q)+v*b.Q=v*b.S by ring] at e
    change _ < Real.exp (v*b.S)-Real.exp (v*b.Q)
    linarith
  have m : v*Real.exp (v*b.q) ≤ v*Real.exp (v*b.Q) := by
    rcases le_total v 0 with hn|hp
    · exact mul_le_mul_of_nonpos_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hqQ hn)) hn
    · exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqQ hp)) hp
  unfold den
  apply sub_neg.mpr
  calc
    _ < (b.S-b.Q)*(b.q*(v*Real.exp (v*b.q))) := mul_lt_mul_of_pos_left l hs
    _ ≤ (b.S-b.Q)*(b.q*(v*Real.exp (v*b.Q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m hq.le) hs.le
    _ = b.q*((b.S-b.Q)*(v*Real.exp (v*b.Q))) := by ring
    _ < _ := mul_lt_mul_of_pos_left r hq

def submitted (c : Cost) (b : Band) : ℝ :=
  let s := b.S-b.Q
  let a := c.v/(2*b.S-s-b.q)
  let up := if c.μ = 0 then a/b.q else c.μ*D c b/den c b
  let dn := if c.μ = 0 then a/s else c.μ*C c b/den c b
  let mean := if c.μ = 0 then (3*b.S^2-3*b.S*s+s^2-b.q^2)/(3*(2*b.S-s-b.q))
    else ((b.S^2-b.Q^2)*C c b-b.q^2*D c b)/(2*den c b)-c.v/(2*c.μ)
  c.h*mean+(c.K+c.k*b.q)*up+(c.L+c.l*s)*dn

def equation39 (c : Cost) (b : Band) : ℝ :=
  let s := b.S-b.Q
  if c.μ = 0 then
    c.h*((3*b.S^2-3*b.S*s+s^2-b.q^2)/(3*(2*b.S-s-b.q)))+
      (c.K/b.q+c.k)*c.v/(2*b.S-s-b.q)+(c.L/s+c.l)*c.v/(2*b.S-s-b.q)
  else
    c.h*((b.S^2-b.Q^2)*C c b/(2*den c b)-b.q^2*D c b/(2*den c b)-c.v/(2*c.μ))+
    ((c.L+c.l*s)*C c b+(c.K+c.k*b.q)*D c b)*c.μ/den c b

theorem allBands (c : Cost) (b : Band) : submitted c b = equation39 c b := by
  by_cases h : c.μ = 0
  · simp only [submitted,equation39,if_pos h,add_assoc]
    exact congrArg (_ + ·) (zeroBranch b c.K c.k c.L c.l c.v)
  · simp only [submitted,equation39,if_neg h]
    exact nonzeroBranch b.q b.Q b.S (b.S-b.Q) (C c b) (D c b) c.h c.K c.k c.L c.l c.v c.μ

theorem values39 (c : Cost) (A : Set ℝ) (M u d : ℝ) (hc : wellFormed c) :
    {v | ∃ b : Band, b.M = M ∧ b.u = u ∧ b.d = d ∧ grid A b ∧
      (c.μ ≠ 0 → den c b < 0) ∧ v = submitted c b} =
    {v | ∃ b : Band, b.M = M ∧ b.u = u ∧ b.d = d ∧ grid A b ∧ v = equation39 c b} := by
  ext v
  simp only [Set.mem_setOf_eq]
  apply exists_congr
  intro b
  have hh : (c.μ ≠ 0 → den c b < 0) = True := eq_true (sign c b hc)
  simp only [hh,true_and,allBands]
#print axioms sign
#print axioms allBands
#print axioms values39
end Search523
end
noncomputable section
namespace Search523
open Set Filter MeasureTheory ProbabilityTheory
variable {b : Band} {X : ℝ → ℝ} {a : Tape}
theorem postInterior (ha : follows b X a) (n : ℕ) : a.post n ∈ Ioo 0 b.S := by
  obtain ⟨h0,h1,h2,_⟩ := b.limits
  cases n with
  | zero =>
    rw [ha.2.2.1,ha.2.1,initial]
    split_ifs <;> constructor <;> linarith
  | succ m =>
    obtain ⟨hl,hu⟩ := (jumpBounds ha m).1
    constructor <;> linarith

theorem actualReset (ha : follows b X a) (n : ℕ) :
    a.post n = X (a.t n) + ∑ j in Finset.range (n+1), a.impulse j := by
  induction n with
  | zero => simp [ha.1,ha.2.2.1]
  | succ n ih =>
    rw [(ha.2.2.2 n).2.2,pre,ih,Finset.sum_range_succ a.impulse (n+1)]
    ring

theorem between (ha : follows b X a) (hc : ContinuousOn X (Ici 0)) (n : ℕ)
    (t : ℝ) (hl : a.t n ≤ t) (hr : t < a.t (n+1)) : pre X a n t ∈ Ioo 0 b.S := by
  have hm : StrictMono a.t := strictMono_nat_of_lt_succ fun n => (ha.2.2.2 n).1.1.1
  have hn : 0 ≤ a.t n := ha.1 ▸ hm.monotone (Nat.zero_le n)
  have hf : ContinuousOn (pre X a n) (Icc (a.t n) t) :=
    (continuousOn_const.add (hc.mono (fun _ h => hn.trans h.1))).sub continuousOn_const
  obtain ⟨hp,hq⟩ := postInterior ha n
  have he : pre X a n (a.t n) = a.post n := by unfold pre; ring
  have bad (r : ℝ) (h : r ∈ Icc (a.t n) t) (hh : pre X a n r = 0 ∨ pre X a n r = b.S) :
      False := by
    have hne : a.t n ≠ r := by
      rintro rfl
      rcases hh with h|h <;> linarith
    exact hr.not_le (((ha.2.2.2 n).1.2 ⟨lt_of_le_of_ne h.1 hne,hh⟩).trans h.2)
  constructor
  · by_contra! h
    obtain ⟨r,hm,hh⟩ := intermediate_value_Icc' hl hf (show 0 ∈ Icc (pre X a n t)
      (pre X a n (a.t n)) from ⟨h,by linarith⟩)
    exact bad r hm (Or.inl hh)
  · by_contra! h
    obtain ⟨r,hm,hh⟩ := intermediate_value_Icc hl hf (show b.S ∈ Icc (pre X a n (a.t n))
      (pre X a n t) from ⟨by linarith,h⟩)
    exact bad r hm (Or.inr hh)

theorem inventorySafe (ha : follows b X a) (hc : ContinuousOn X (Ici 0))
    (t : ℝ) (ht : 0 ≤ t) : inventory X a t ∈ Icc 0 b.M := by
  obtain ⟨n,hn,hg,e⟩ := finiteInventory ha hc t ht
  obtain ⟨hp,hq⟩ := between ha hc n t hn hg
  unfold pre at hp hq
  have hu := b.limits.2.2.2.1
  rw [e]
  constructor <;> linarith [actualReset ha n]

abbrev Path := {w : ℝ → ℝ // ContinuousOn w (Ici 0)}
def hist (t : ℝ) : MeasurableSpace Path :=
  ⨆ r : Icc 0 t, MeasurableSpace.comap (fun w : Path => w.val r.val) inferInstance
def prior (T : Path → ℝ) := MeasurableSpace.generateFrom
  {A : Set Path | MeasurableSet[hist 0] A ∨ ∃ t : ℝ, 0 ≤ t ∧ ∃ B : Set Path,
    MeasurableSet[hist t] B ∧ A = B ∩ {w | t < T w}}
def timing (A : Path → Tape) :=
  ∀ n, (∀ t : ℝ, 0 ≤ t → MeasurableSet[hist t] {w | (A w).t n ≤ t}) ∧
    Measurable[prior (fun w => (A w).t n)] (fun w => (A w).impulse n)
def law (c : Cost) (x : ℝ) (P : Measure Path) :=
  IsProbabilityMeasure P ∧ (∀ᵐ w ∂P, w.val 0 = x) ∧
  ∀ s t : ℝ, 0 ≤ s → s < t → ∀ A : Set Path, MeasurableSet[hist s] A →
    ∀ B : Set ℝ, MeasurableSet B →
    P (A ∩ {w | w.val t - w.val s ∈ B}) =
    P A * gaussianReal (c.μ*(t-s)) (Real.toNNReal (c.v*(t-s))) B
theorem simultaneousSafety (b : Band) (c : Cost) (x : ℝ) (P : Measure Path) (A : Path → Tape)
    (_ : law c x P) (h : ∀ᵐ w ∂P, follows b w.val (A w)) :
    ∀ᵐ w ∂P, Tendsto (A w).t atTop atTop ∧
      (∀ n, (A w).t n < (A w).t (n+1) ∧ (A w).impulse (n+1) ∈ Icc (-b.d) b.u) ∧
      ∀ t, 0 < t → inventory w.val (A w) t ∈ Icc 0 b.M := by
  exact h.mono fun w hw => ⟨noExplosion hw w.property,
    fun n => ⟨(hw.2.2.2 n).1.1.1,(jumpBounds hw n).2⟩,
    fun t ht => inventorySafe hw w.property t ht.le⟩

theorem observable (A : Path → Tape) (ha : timing A) (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    MeasurableSet[hist s] {w | s < (A w).t n} := by
  simpa only [Set.compl_setOf,not_le] using ((ha n).1 s hs).compl
#print axioms postInterior
#print axioms actualReset
#print axioms between
#print axioms inventorySafe
#print axioms simultaneousSafety
#print axioms observable
end Search523
end
noncomputable section
namespace Search523
open MeasureTheory Set Filter
-- Joint graph over a single control band, all nonnegative starting levels,
-- both asymptotic evaluations, and the cost used in the optimization.
abbrev Laws := ℝ → Measure Path
def tracks (P : Laws) (b : Band) (A : Path → Tape) :=
  timing A ∧ ∀ x : ℝ, 0 ≤ x → ∀ᵐ w ∂P x, follows b w.val (A w)
def safeAll (P : Laws) (b : Band) (A : Path → Tape) :=
  ∀ x : ℝ, 0 ≤ x → ∀ᵐ w ∂P x, Tendsto (A w).t atTop atTop ∧
    (∀ n, (A w).t n < (A w).t (n+1) ∧ (A w).impulse (n+1) ∈ Icc (-b.d) b.u) ∧
    ∀ t, 0 < t → inventory w.val (A w) t ∈ Icc 0 b.M
def evaluations (c : Cost) (P : Laws) (A : Path → Tape) (x : ℝ) :=
  averages c (P x) (fun w => w.val) A
def graph (direct : Bool) (P : Laws) (c : Cost) (G : Set ℝ) (M u d : ℝ) :=
  {z : Band × (ℝ → ℝ × ℝ) × ℝ | ∃ A : Path → Tape,
    z.1.M = M ∧ z.1.u = u ∧ z.1.d = d ∧ grid G z.1 ∧ tracks P z.1 A ∧
    (∀ x : ℝ, 0 ≤ x → z.2.1 x = evaluations c P A x) ∧
    (if direct then z.2.2 = equation39 c z.1
      else safeAll P z.1 A ∧ (c.μ ≠ 0 → den c z.1 < 0) ∧ z.2.2 = submitted c z.1)}

theorem controlsAndValues (P : Laws) (c : Cost) (G : Set ℝ) (M u d : ℝ)
    (hc : wellFormed c) (hp : ∀ x : ℝ, 0 ≤ x → law c x (P x)) :
    graph true P c G M u d = graph false P c G M u d := by
  ext z
  constructor
  · rintro ⟨A,hM,hu,hd,hg,ha,hv,h⟩
    refine ⟨A,hM,hu,hd,hg,ha,hv,?_⟩
    simp only [Bool.false_eq_true,if_false,allBands]
    exact ⟨fun x hx => simultaneousSafety z.1 c x (P x) A (hp x hx) (ha.2 x hx),
      sign c z.1 hc,h⟩
  rintro ⟨A,hM,hu,hd,hg,ha,hv,h⟩
  refine ⟨A,hM,hu,hd,hg,ha,hv,?_⟩
  simp only [Bool.false_eq_true,if_false,allBands] at h
  exact h.2.2

theorem bothCriteria (P : Laws) (c : Cost) (b : Band) (A B : Path → Tape)
    (ha : tracks P b A) (hb : tracks P b B) :
    ∀ x : ℝ, 0 ≤ x → evaluations c P A x = evaluations c P B x :=
  fun x hx => pathCost b c (P x) (fun w => w.val) A B (ha.2 x hx) (hb.2 x hx)

-- A common admissible comparison, e.g. a requested decision and its two
-- long-run averages, can be kept under an arbitrary restriction on bands.
theorem constrainedOptima (P : Laws) (c : Cost) (G : Set ℝ) (M u d : ℝ)
    (hc : wellFormed c) (hp : ∀ x : ℝ, 0 ≤ x → law c x (P x))
    (K : Set Band) :
    sInf {v | ∃ b ∈ K, ∃ a, (b,a,v) ∈ graph true P c G M u d} =
    sInf {v | ∃ b ∈ K, ∃ a, (b,a,v) ∈ graph false P c G M u d} := by
  rw [controlsAndValues P c G M u d hc hp]
#print axioms controlsAndValues
#print axioms bothCriteria
#print axioms constrainedOptima
end Search523
end


noncomputable section
namespace Search523
open MeasureTheory Set Filter
-- Include both average-cost identities, for all initial states, as equations.
-- No use of a totalized infimum for the empty set or unattained optima.
def direct26 (P : Laws) (c : Cost) (M u d : ℝ) (b : Band) (v : ℝ) :=
  b.M = M ∧ b.u = u ∧ b.d = d ∧ v = equation39 c b ∧
  ∃ A, tracks P b A ∧ ∀ x, 0 ≤ x →
    (evaluations c P A x).1 = v ∧ (evaluations c P A x).2 = v
def manuscript26 (P : Laws) (c : Cost) (M u d : ℝ) (b : Band) (v : ℝ) :=
  b.M = M ∧ b.u = u ∧ b.d = d ∧
  ∃ A, tracks P b A ∧ safeAll P b A ∧ (c.μ ≠ 0 → den c b < 0) ∧
    (∀ x, 0 ≤ x → evaluations c P A x = (v,v)) ∧ submitted c b = v
theorem averageGraph26 (P : Laws) (c : Cost) (M u d : ℝ)
    (hc : wellFormed c) (hp : ∀ x : ℝ, 0 ≤ x → law c x (P x)) :
    direct26 P c M u d = manuscript26 P c M u d := by
  funext b v
  apply propext
  constructor
  · rintro ⟨hM,hu,hd,he,A,ha,hx⟩
    refine ⟨hM,hu,hd,A,ha,fun x h => simultaneousSafety b c x (P x) A (hp x h)
      (ha.2 x h),sign c b hc,fun x h => Prod.ext (hx x h).1 (hx x h).2,?_⟩
    exact (allBands c b).trans he.symm
  · rintro ⟨hM,hu,hd,A,ha,_,_,hx,he⟩
    refine ⟨hM,hu,hd,he.symm.trans (allBands c b),A,ha,?_⟩
    intro x h
    rw [hx x h]
    exact ⟨rfl,rfl⟩
def best26 (f : Band → ℝ → Prop) (b : Band) (v : ℝ) :=
  f b v ∧ ∀ b' w, f b' w → v ≤ w
theorem optimum26 (P : Laws) (c : Cost) (M u d : ℝ)
    (hc : wellFormed c) (hp : ∀ x : ℝ, 0 ≤ x → law c x (P x)) :
    best26 (direct26 P c M u d) = best26 (manuscript26 P c M u d) := by
  rw [averageGraph26 P c M u d hc hp]
-- Independently compare the closed-form optimization on the full continuum
-- even in the absence of an explicit Brownian tape.
theorem closed26 (c : Cost) (M u d : ℝ) (hc : wellFormed c) :
    best26 (fun b v => b.M=M ∧ b.u=u ∧ b.d=d ∧ equation39 c b=v) =
    best26 (fun b v => b.M=M ∧ b.u=u ∧ b.d=d ∧ (c.μ ≠ 0 → den c b < 0) ∧
        submitted c b=v) := by
  apply congrArg best26
  funext b v
  simp only [allBands,eq_true (sign c b hc),true_and]
#print axioms averageGraph26
#print axioms optimum26
#print axioms closed26
end Search523
end