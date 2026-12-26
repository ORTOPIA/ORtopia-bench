
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Submission
import CheckSubmission
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open WholeReference MeasureTheory
open scoped ENNReal
namespace Observability
noncomputable section

-- Ask 2 for the first unit of time. From time 1 onward use 1/2 if
-- an arrival was observed before the review, 2 otherwise.
def review (h : List Event) : ℝ := if h.isEmpty then 2 else 1/2
def oldPrice : Policy := fun _ _ => 2
def newVisit (h : List Event) : List Event :=
  visit 1 (fun _ r => review r) (3/2) (3/4) h
def missed (t v : ℝ) := visit 1 oldPrice t v []

theorem noSalesOnlyImplementation (t v : ℝ) (ht : 0 < t) (ht' : t < 1) (hv : v ≤ 1) :
    purchases (missed t v) = purchases [] ∧
    (¬∃ f : List Sale → ℝ, f (purchases (missed t v)) = review (missed t v) ∧
      f (purchases []) = review []) ∧
    purchases (newVisit (missed t v)) = [((3:ℝ)/2, (1:ℝ)/2)] ∧
    purchases (newVisit []) = [] ∧
    revenueThrough (purchases (newVisit (missed t v))) 2 = 1/2 ∧
    revenueThrough (purchases (newVisit [])) 2 = 0 := by
  have h : ¬(2:ℝ) ≤ v := by linarith
  norm_num [newVisit,missed,visit,oldPrice,review,purchases,h,revenueThrough]
  all_goals rintro f hf hg; linarith

def firstBy (t : ℝ) : Set WholeReference.Path := {w | (w 0).1 ≤ t ∧ (w 0).2 ≤ 1}
theorem waitMass {p : Parameter} (d : Input p) (h : processLaw d) (hc : d.cdf 1 = 1) (t : ℝ) :
    d.law (firstBy t) = ENNReal.ofReal (waitCDF d.rate t) := by
  simpa [firstBy,hc] using h.2.1 ({0} : Finset Nat) (fun _ => t) (fun _ => 1)
theorem positiveWindow {p : Parameter} (d : Input p) (h : processLaw d)
    (hc : d.cdf 1 = 1) (hr : 0 < d.rate) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < d.law (firstBy b \ firstBy a) := by
  have step : d.law (firstBy a) < d.law (firstBy b) := by
    rw [waitMass d h hc,waitMass d h hc]
    have hb := ha.trans_lt hab
    have hba : Real.exp (-d.rate*b) < Real.exp (-d.rate*a) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (neg_lt_zero.mpr hr))
    simp only [waitCDF,if_neg (not_lt.mpr ha),if_neg (not_lt.mpr hb.le)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) ha)))).mpr
      (sub_lt_sub_left hba 1)
  by_contra bad
  have hz := le_of_not_gt bad
  have sub : firstBy b ⊆ firstBy a ∪ (firstBy b \ firstBy a) := by
    intro w hw
    by_cases hwa : w ∈ firstBy a
    · exact Or.inl hwa
    · exact Or.inr ⟨hw,hwa⟩
  exact step.not_le ((measure_mono sub).trans ((measure_union_le _ _).trans
    (by simpa using add_le_add (le_refl (d.law (firstBy a))) hz)))
theorem bothWindows {p : Parameter} (d : Input p) (h : processLaw d)
    (hc : d.cdf 1 = 1) (hr : 0 < d.rate) :
    0 < d.law (firstBy (1/2) \ firstBy 0) ∧ 0 < d.law (firstBy 2 \ firstBy 1) :=
  ⟨positiveWindow d h hc hr (by norm_num) (by norm_num),
    positiveWindow d h hc hr (by norm_num) (by norm_num)⟩
#print axioms noSalesOnlyImplementation
#print axioms bothWindows
end
end Observability

-- Start of r23 mathematical audit
namespace R23Ledger
open WholeReference MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {p : Parameter}

-- Every recorded purchase has an eligible unit and a customer willing to pay the quote.
def sound (c P : ℝ) (h : List Event) :=
  ((purchases h).length:ℝ) ≤ c ∧ ∀ r ∈ purchases h, r.2 ≤ P
theorem oneVisit (c P t v : ℝ) (q : Policy) (h : List Event) (hw : v ≤ P) (hh : sound c P h) :
    sound c P (visit c q t v h) := by
  by_cases ok : (((purchases h).length+1:Nat):ℝ) ≤ c ∧ q t h ≤ v
  · have e : purchases (visit c q t v h) = purchases h ++ [(t,q t h)] := by
      simp only [visit, show (decide ((((purchases h).length+1:Nat):ℝ) ≤ c ∧ q t h ≤ v)) = true from decide_eq_true ok]
      simp [purchases]
    unfold sound
    rw [e]
    constructor
    · simpa using ok.1
    · intro r hr
      rcases List.mem_append.mp hr with h1|h1
      · exact hh.2 _ h1
      · simp only [List.mem_singleton] at h1
        subst r
        exact ok.2.trans hw
  · have e : purchases (visit c q t v h) = purchases h := by
      simp only [visit, show (decide ((((purchases h).length+1:Nat):ℝ) ≤ c ∧ q t h ≤ v)) = false from decide_eq_false ok]
      simp [purchases]
    unfold sound
    rw [e]
    exact hh

theorem history_valid (d : Input p) (x : Feedback) (w : WholeReference.Path)
    (hc : 0 ≤ d.capacity) (hw : ∀ k, (w k).2 ≤ d.upper) :
    sound d.capacity d.upper (history d x w) := by
  have go (ks : List ℕ) (h : List Event) (hh : sound d.capacity d.upper h) :
      sound d.capacity d.upper (ks.foldl
        (fun past k => visit d.capacity x.quote (arrival w k) (w k).2 past) h) := by
    induction ks generalizing h with
    | nil => exact hh
    | cons k ks ih => exact ih _ (oneVisit _ _ _ _ _ _ (hw k) hh)
  exact go _ [] (by simp [sound,purchases,hc])

lemma cashBound (P t : ℝ) (hp : 0 ≤ P) (s : List Sale)
    (hs : ∀ y ∈ s, y.2 ≤ P) :
    revenueThrough s t ≤ (s.length:ℝ)*P := by
  have aux (a : ℝ) :
      ((s.filter (fun y => decide (y.1≤t))).map Prod.snd).foldl (·+·) a
        ≤ a + (s.length:ℝ)*P := by
    induction s generalizing a with
    | nil => simp
    | cons y s ih =>
      have hy := hs y (by simp)
      have hh : ∀ z ∈ s, z.2 ≤ P := fun z hz => hs z (List.mem_cons_of_mem _ hz)
      by_cases he : y.1 ≤ t
      · simp [he]
        linarith [ih hh (a+y.2)]
      · simp [he]
        linarith [ih hh a]
  simpa [revenueThrough] using aux 0

theorem profit_bound (d : Input p) (x : Feedback) (w : WholeReference.Path)
    (hd : legal d) (hw : ∀ k, (w k).2 ≤ d.upper) :
    ledger d x w ≤ (⌊d.capacity⌋₊:ℝ)*d.upper := by
  obtain ⟨_,hc,_,hp,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hm,_⟩ := hd
  obtain ⟨hlen,hw'⟩ := history_valid d x w hc hw
  have hfloor : ((sales d x w).length:ℝ) ≤ (⌊d.capacity⌋₊:ℝ) := by
    exact_mod_cast Nat.le_floor hlen
  have hpos : 0 ≤ ∑ i, (d.salesPenalty i *
      max (target (d.salesTarget i) - salesThrough (sales d x w) (d.deadline i)) 0 +
      d.cashPenalty i * max (target (d.cashTarget i) - revenueThrough (sales d x w) (d.deadline i)) 0) :=
    Finset.sum_nonneg (fun i _ => add_nonneg
      (mul_nonneg (hm i).2.2.1.le (le_max_right _ _))
      (mul_nonneg (hm i).2.2.2.1.le (le_max_right _ _)))
  exact (sub_le_self _ hpos).trans
    ((cashBound _ _ hp.le (sales d x w) hw').trans (mul_le_mul_of_nonneg_right hfloor hp.le))

theorem tail_safe (d : Input p) (x : Feedback) (hd : legal d)
    (hw : ∀ᵐ w ∂d.law, ∀ k, (w k).2 ≤ d.upper) :
    (∫⁻ w, ENNReal.ofReal (ledger d x w) ∂d.law) < ⊤ := by
  have hu : d.law Set.univ = 1 := hd.2.2.2.2.1.1
  calc
    _ ≤ ∫⁻ _w, ENNReal.ofReal ((⌊d.capacity⌋₊:ℝ)*d.upper) ∂d.law := by
      apply lintegral_mono_ae
      filter_upwards [hw] with w hv
      exact ENNReal.ofReal_le_ofReal (profit_bound d x w hd hv)
    _ < ⊤ := by rw [lintegral_const,hu,mul_one]; exact ENNReal.ofReal_lt_top
#print axioms oneVisit
#print axioms history_valid
#print axioms cashBound
#print axioms profit_bound
#print axioms tail_safe
end
end R23Ledger
namespace R23Ledger
open WholeReference MeasureTheory
open scoped ENNReal
noncomputable section
variable {p : Parameter}

def box (k : ℕ) (t b : ℝ) : Set WholeReference.Path :=
  {w | (w k).1 ≤ t ∧ (w k).2 ≤ b}
theorem marks (d : Input p) (hd : legal d) :
    ∀ᵐ w ∂d.law, ∀ k, (w k).2 ≤ d.upper := by
  have law := hd.2.2.2.2.1
  have hc := hd.2.2.2.2.2.1
  apply ae_all_iff.mpr
  intro k
  have cdf (t b : ℝ) (h : d.upper ≤ b) :
      d.law (box k t b) = ENNReal.ofReal (waitCDF d.rate t) := by
    simpa [box,(hc b).2.2.2 h] using law.2.1 ({k} : Finset ℕ) (fun _ => t) (fun _ => b)
  have ae (n : ℕ) : ∀ᵐ w ∂d.law, w ∈ box k n (max n d.upper) → w ∈ box k n d.upper := by
    have hm : MeasurableSet (box k n d.upper) := by
      have h : Measurable (fun w : WholeReference.Path => w k) := measurable_pi_apply k
      have ha : MeasurableSet {w : WholeReference.Path | (w k).1 ≤ (n:ℝ)} :=
        measurableSet_le h.fst (show Measurable (fun _ : WholeReference.Path => (n:ℝ)) from measurable_const)
      have hb : MeasurableSet {w : WholeReference.Path | (w k).2 ≤ d.upper} :=
        measurableSet_le h.snd (show Measurable (fun _ : WholeReference.Path => d.upper) from measurable_const)
      exact ha.inter hb
    have hsub : box k n d.upper ⊆ box k n (max n d.upper) :=
      fun _ h => ⟨h.1,h.2.trans (le_max_right _ _)⟩
    have hfin : d.law (box k n d.upper) ≠ ⊤ := by
      rw [cdf _ _ le_rfl]; exact ENNReal.ofReal_ne_top
    rw [ae_iff]
    have hx : {w | ¬(w ∈ box k n (max n d.upper) → w ∈ box k n d.upper)} =
        box k n (max n d.upper) \ box k n d.upper := by ext; simp
    rw [hx,measure_diff hsub hm hfin,cdf _ _ (le_max_right _ _),cdf _ _ le_rfl,tsub_self]
  filter_upwards [ae_all_iff.mpr ae] with w hw
  obtain ⟨n,hn⟩ := exists_nat_gt (max (w k).1 (w k).2)
  have left := (le_max_left _ _).trans hn.le
  have right := (le_max_right _ _).trans hn.le
  exact (hw n ⟨left,right.trans (le_max_left _ _)⟩).2

theorem positive_finite (d : Input p) (x : Feedback) (hd : legal d) :
    (∫⁻ w, ENNReal.ofReal (ledger d x w) ∂d.law) < ⊤ :=
  tail_safe d x hd (marks d hd)

theorem defined_payoff (d : Input p) (x : Feedback) (hd : legal d) :
    (∫⁻ w, ENNReal.ofReal (profit d x w) ∂d.law) < ⊤ ∧ (submitted p).value d x = payoff d x :=
  ⟨positive_finite d x hd,sameExpectedRevenue d x⟩

theorem quoted (d : Input p) (x y : Feedback) (hx : admissible d x)
    (hy : admissible d y) (same : ∀ᵐ w ∂d.law, pathPrice d x w = pathPrice d y w) :
    ∀ᵐ w ∂d.law, ∀ t ∈ Set.Ioc 0 d.horizon,
      x.quote t ((history d x w).filter (fun e => decide (e.1 < t))) =
      y.quote t ((history d y w).filter (fun e => decide (e.1 < t))) := by
  filter_upwards [hx.2.2.2,hy.2.2.2,same] with w h₁ h₂ he
  intro t ht
  have h := h₁.2.2 t ht
  rw [he] at h
  exact tendsto_nhds_unique h (h₂.2.2 t ht)
#print axioms marks
#print axioms positive_finite
#print axioms quoted
#print axioms defined_payoff
end
end R23Ledger

-- Start R24
namespace Replay24
open WholeReference MeasureTheory
noncomputable section
variable {p : Parameter} (d : Input p) (x : Feedback) (w : WholeReference.Path)
def prefixLog (n : ℕ) :=
  (List.range n).foldl (fun past k =>
    visit d.capacity x.quote (arrival w k) (w k).2 past) []
theorem step (n : ℕ) :
    prefixLog d x w (n+1) = visit d.capacity x.quote (arrival w n) (w n).2 (prefixLog d x w n) := by
  simp [prefixLog,List.range_succ]
theorem earlier (k n : ℕ) (inc : StrictMono (arrival w)) :
    ((prefixLog d x w n).filter (fun r => decide (r.1 < arrival w k))) =
      prefixLog d x w (min n k) := by
  induction n with
  | zero => simp [prefixLog]
  | succ n ih =>
    rw [step,visit,List.filter_append,ih]
    by_cases e : n < k
    · rw [min_eq_left e.le,min_eq_left (show n.succ ≤ k by omega),step,visit]
      simp [inc e]
    · rw [min_eq_right (le_of_not_gt e),min_eq_right (by omega)]
      simp [not_lt.mpr (inc.monotone (le_of_not_gt e))]

theorem timing (pos : ∀ k, 0 < (w k).1) (k : ℕ) (hk : k < visits d w) :
    StrictMono (arrival w) ∧ arrival w k ∈ Set.Ioc 0 d.horizon := by
  have mono : StrictMono (arrival w) := by
    apply strictMono_nat_of_lt_succ
    intro n
    unfold arrival
    rw [Finset.sum_range_succ _ (n+1)]
    exact lt_add_of_pos_right _ (pos _)
  refine ⟨mono,(show 0 < arrival w 0 by simpa [arrival] using pos 0).trans_le
    (mono.monotone (Nat.zero_le _)),?_⟩
  unfold visits at hk
  split at hk
  · rename_i h
    exact le_of_not_gt (Nat.find_min h hk)
  · omega

theorem replay (y : Feedback) (hd : legal d) (hx : admissible d x) (hy : admissible d y)
    (eq : ∀ᵐ u ∂d.law, pathPrice d x u = pathPrice d y u) :
    ∀ᵐ u ∂d.law, history d x u = history d y u ∧ ledger d x u = ledger d y u := by
  filter_upwards [hd.2.2.2.2.1.2.2, R23Ledger.quoted d x y hx hy eq] with u hu he
  have logs (n : ℕ) (hn : n ≤ visits d u) : prefixLog d x u n = prefixLog d y u n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨mono,ht⟩ := timing d u hu.1 n hn
      have qq := he _ ht
      change x.quote _ ((prefixLog d x u (visits d u)).filter _) =
        y.quote _ ((prefixLog d y u (visits d u)).filter _) at qq
      rw [earlier _ _ _ _ _ mono,earlier _ _ _ _ _ mono,min_eq_right (by omega)] at qq
      have hp := ih (by omega)
      rw [step,step,visit,visit,qq,hp]
  have h : history d x u = history d y u := logs _ le_rfl
  exact ⟨h,by unfold ledger; rw [h]⟩

theorem payoffIdentified (y : Feedback) (hd : legal d) (hx : admissible d x) (hy : admissible d y)
    (eq : ∀ᵐ u ∂d.law, pathPrice d x u = pathPrice d y u) :
    (submitted p).value d x = (model p).value d y := by
  have h := replay d x y hd hx hy eq
  rw [←sameExpectedRevenue d y]
  unfold submitted
  dsimp
  congr 2
  all_goals
    apply lintegral_congr_ae
    filter_upwards [h] with u hu
    rw [hu.2]

def reference (d : Input p) := {a | ∃ y, admissible d y ∧ payoff d y = a}
def policies (d : Input p) := {a | ∃ y, admissible d y ∧ (submitted p).value d y = a}
theorem optimum (hd : legal d) : policies d = reference d ∧ sSup (policies d) = sSup (reference d) := by
  have h : policies d = reference d := by
    ext a
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,(payoffIdentified d y y hd hy hy (by simp)).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,payoffIdentified d y y hd hy hy (by simp)⟩
  exact ⟨h,congrArg sSup h⟩
#print axioms earlier
#print axioms timing
#print axioms replay
#print axioms payoffIdentified
#print axioms optimum
end
end Replay24

namespace Inventory486
open WholeReference MeasureTheory Filter Set
open scoped Topology
noncomputable section
def logAt (s : List Sale) (t : ℝ) := s.filter (fun a => decide (a.1 ≤ t))
def prior (s : List Sale) (t : ℝ) := s.filter (fun a => decide (a.1 < t))
def cash (s : List Sale) := (s.map Prod.snd).foldl (·+·) 0
def accounts (s : List Sale) (t : ℝ) := ((salesThrough s t:ℝ),revenueThrough s t)

theorem monotoneLog (s : List Sale) (t u : ℝ) (h : t ≤ u) :
    (logAt s t).length ≤ (logAt s u).length ∧
    ((logAt s t).length = (logAt s u).length → logAt s t = logAt s u) := by
  induction s with
  | nil => simp [logAt]
  | cons a s ih =>
    have m := ih.1
    have e := ih.2
    unfold logAt at m e ⊢
    by_cases ht : a.1 ≤ t
    · simp [ht,ht.trans h,m]
      exact e
    · by_cases hu : a.1 ≤ u
      · simp [ht,hu]; constructor <;> intros <;> omega
      · simp [ht,hu,m]
        exact e

theorem rightLog (s : List Sale) (t : ℝ) :
    ∀ᶠ u in 𝓝[≥] t, logAt s u = logAt s t := by
  induction s with
  | nil => exact Filter.eventually_of_forall fun _ => rfl
  | cons a s ih =>
    by_cases e : a.1 ≤ t
    · filter_upwards [ih,self_mem_nhdsWithin] with u hu h
      unfold logAt at hu ⊢
      simp [e,e.trans h,hu]
    · filter_upwards [ih,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge e))] with u hu h
      unfold logAt at hu ⊢
      simp [e,not_le.mpr (show u < a.1 from h),hu]

theorem leftLog (s : List Sale) (t : ℝ) :
    ∀ᶠ u in 𝓝[<] t, logAt s u = prior s t := by
  induction s with
  | nil => exact Filter.eventually_of_forall fun _ => rfl
  | cons a s ih =>
    by_cases e : a.1 < t
    · filter_upwards [ih,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds e)] with u hu h
      unfold logAt prior at *
      simp [e,(show a.1 < u from h).le,hu]
    · filter_upwards [ih,self_mem_nhdsWithin] with u hu h
      unfold logAt prior at *
      simp [e,not_le.mpr ((show u < t from h).trans_le (le_of_not_gt e)),hu]

theorem cadlag (s : List Sale) (t : ℝ) :
    ContinuousWithinAt (accounts s) (Ici t) t ∧
    Tendsto (accounts s) (𝓝[<] t) (𝓝 (((prior s t).length:ℝ), cash (prior s t))) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [rightLog s t] with u h
    exact congrArg (fun z : List Sale => ((z.length:ℝ),cash z)) h.symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [leftLog s t] with u h
    exact congrArg (fun z : List Sale => ((z.length:ℝ),cash z)) h.symm

theorem inventory {p : Parameter} (d : Input p) (x : Feedback) (h : admissible d x) :
    ∀ᵐ w ∂d.law, ∀ t u : ℝ, t ≤ u →
      let s := sales d x w
      salesThrough s t ≤ salesThrough s u ∧ salesThrough s u ≤ ⌊d.capacity⌋₊ ∧
      (d.capacity-(salesThrough s t:ℝ) < 1 → accounts s u = accounts s t) ∧
      ContinuousWithinAt (accounts s) (Ici t) t ∧
      ∃ v, Tendsto (accounts s) (𝓝[<] t) (𝓝 v) := by
  filter_upwards [h.2.2.2] with w hw
  intro t u ht
  let s := sales d x w
  have hu : (logAt s u).length ≤ s.length := List.length_filter_le _ _
  have hc : (logAt s u).length ≤ ⌊d.capacity⌋₊ := hu.trans (Nat.le_floor hw.1)
  obtain ⟨mono,eq⟩ := monotoneLog s t u ht
  refine ⟨mono,hc,?_,(cadlag s t).1,_,(cadlag s t).2⟩
  intro low
  change d.capacity-((logAt s t).length:ℝ) < 1 at low
  have e : (logAt s t).length = (logAt s u).length := by
    by_contra bad
    have lt := lt_of_le_of_ne mono bad
    have lo : ((logAt s t).length:ℝ)+1 ≤ (logAt s u).length := by exact_mod_cast lt
    have hi : ((logAt s u).length:ℝ) ≤ d.capacity :=
      (Nat.cast_le.mpr hu).trans hw.1
    linarith
  exact congrArg (fun z : List Sale => ((z.length:ℝ),cash z)) (eq e).symm
#print axioms monotoneLog
#print axioms rightLog
#print axioms leftLog
#print axioms cadlag
#print axioms inventory
end
end Inventory486

namespace Replay24
open WholeReference MeasureTheory
noncomputable section
variable {p : Parameter} (d : Input p) (x : Feedback)
-- This is the optional certificate task. It never restricts the original supremum.
def cert (J : Feedback → EReal) (L U : ℝ) :=
  admissible d x ∧ (L : EReal) ≤ J x ∧
  (∀ y, admissible d y → J y ≤ (U : EReal)) ∧
  (∃ a b : ℝ, J x = (a : EReal) ∧ sSup {v | ∃ y, admissible d y ∧ J y = v} = (b : EReal) ∧
    L ≤ a ∧ a ≤ b ∧ b ≤ U ∧ 0 ≤ b-a ∧ b-a ≤ U-L)
theorem certified (J : Feedback → EReal) (L U : ℝ) :
    cert d x J L U ↔ admissible d x ∧ (L : EReal) ≤ J x ∧
      ∀ y, admissible d y → J y ≤ (U : EReal) := by
  constructor
  · exact fun h => ⟨h.1,h.2.1,h.2.2.1⟩
  rintro ⟨hx,hl,hu⟩
  let b := sSup {v | ∃ y, admissible d y ∧ J y = v}
  have hm : J x ≤ b := le_sSup (show J x ∈ {v | ∃ y, admissible d y ∧ J y = v}
    from ⟨x,hx,rfl⟩)
  have ht : b ≤ (U:EReal) := by
    apply sSup_le
    rintro v ⟨y,hy,rfl⟩
    exact hu y hy
  have fin (v : EReal) (lo : (L:EReal) ≤ v) (hi : v ≤ (U:EReal)) :
      (v.toReal : EReal) = v :=
    EReal.coe_toReal (ne_of_lt (hi.trans_lt (EReal.coe_lt_top U)))
      (ne_of_gt ((EReal.bot_lt_coe L).trans_le lo))
  have a1 := fin _ hl (hu x hx)
  have b1 := fin b (hl.trans hm) ht
  have h₁ : L ≤ (J x).toReal := EReal.coe_le_coe_iff.mp (by rw [a1];exact hl)
  have h₂ : (J x).toReal ≤ b.toReal := EReal.coe_le_coe_iff.mp (by rw [a1,b1];exact hm)
  have h₃ : b.toReal ≤ U := EReal.coe_le_coe_iff.mp (by rw [b1];exact ht)
  exact ⟨hx,hl,hu,_,_,a1.symm,b1.symm,h₁,h₂,h₃,sub_nonneg.mpr h₂,sub_le_sub h₃ h₁⟩

theorem sameCertificates (hd : legal d) (L U : ℝ) :
    cert d x ((submitted p).value d) L U ↔
      admissible d x ∧ (L:EReal) ≤ payoff d x ∧
        ∀ y, admissible d y → payoff d y ≤ (U:EReal) := by
  rw [certified]
  have eq (y : Feedback) (hy : admissible d y) :
      (submitted p).value d y = payoff d y :=
    payoffIdentified d y y hd hy hy (by simp)
  constructor
  · rintro ⟨hx,l,u⟩
    exact ⟨hx,(eq x hx) ▸ l,fun y hy => by rw [←eq y hy];exact u y hy⟩
  · rintro ⟨hx,l,u⟩
    exact ⟨hx,by rw [eq x hx];exact l,fun y hy => by rw [eq y hy];exact u y hy⟩
#print axioms certified
#print axioms sameCertificates
end
end Replay24
