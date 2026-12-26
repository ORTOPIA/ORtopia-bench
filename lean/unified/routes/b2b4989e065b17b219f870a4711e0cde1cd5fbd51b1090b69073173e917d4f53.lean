import Upgrade
import Mathlib.MeasureTheory.Integral.Bochner
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
open MeasureTheory Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {p : GParam}
structure Data (p : GParam) [MeasurableSpace p.Omega] where
  raw : GInput p
  μ : Measure p.Omega
  prob : IsProbabilityMeasure μ
  measurable : ∀ t, Measurable (fun w => raw.uniformDraw w t)
  noAtom : ∀ t a, ∀ᵐ w ∂μ, raw.uniformDraw w t ≠ a
variable [MeasurableSpace p.Omega]
def read (a : Data p) : GInput p :=
  {a.raw with
   history := fun t q z => a.raw.history t (fun i => if i < t then q i else 0)
       (fun i => i < t ∧ z i)
   expect := fun f => ∫ w, f w ∂a.μ
   almostSure := fun e => ∀ᵐ w ∂a.μ, e w}
structure Law (d : GInput p) : Prop where
  maskHistory : ∀ t a b, d.history t a b =
    d.history t (fun i => if i < t then a i else 0) (fun i => i < t ∧ b i)
  mono : ∀ a b, d.almostSure a → (∀ w, a w → b w) → d.almostSure b
  meet : ∀ a b, d.almostSure a → d.almostSure b → d.almostSure (fun w => a w ∧ b w)
  congr : ∀ f g, d.almostSure (fun w => f w = g w) → d.expect f = d.expect g
theorem laws (a : Data p) : Law (read a) := by
  constructor
  · intro t b c
    simp [read]
    congr 1
    funext i
    by_cases h : i < t <;> simp [h]
  · exact fun _ _ h g => Filter.Eventually.mono (show ∀ᵐ w ∂a.μ, _ from h) g
  · exact fun _ _ h g => Filter.Eventually.and h g
  · exact fun _ _ h => integral_congr_ae h

def prior (x : GPlan p) (n : ℕ) (w : p.Omega) (i : Fin n) : Fin 2 :=
  if x.sold w i.val then 1 else 0
def action (d : GInput p) (x : GPlan p) :=
  ∀ w t, x.quoted w t = x.rule (d.history t (fun u => if u < t then x.quoted w u else 0)
        (fun u => u < t ∧ x.sold w u))
theorem code (d : GInput p) (x : GPlan p) (hq : action d x) (n : ℕ) :
    ∃ r : (Fin n → Fin 2) → ℝ, ∀ w, x.quoted w n = r (prior x n w) := by
  have agree (w v : p.Omega) (h : prior x n w = prior x n v) : x.quoted w n = x.quoted v n := by
    have sales (i : ℕ) (hi : i < n) : x.sold w i ↔ x.sold v i := by
      have hh := congrFun h ⟨i,hi⟩
      by_cases b : x.sold w i <;> by_cases c : x.sold v i <;> simp [prior,b,c] at hh ⊢
    suffices same : ∀ t, t ≤ n → x.quoted w t = x.quoted v t from same n le_rfl
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      rw [hq w t,hq v t]
      congr 2
      · funext i
        split
        · next hi => exact ih i hi (hi.le.trans ht)
        · rfl
      · funext i
        by_cases hi : i < t
        · simp [hi,sales i (hi.trans_le ht)]
        · simp [hi]
  let r := fun z => if h : ∃ w, prior x n w = z then x.quoted (choose h) n else 0
  refine ⟨r,fun w => ?_⟩
  have hw : ∃ v, prior x n v = prior x n w := ⟨w,rfl⟩
  dsimp only [r]
  rw [dif_pos hw]
  exact agree _ _ (choose_spec hw).symm

theorem noTie (a : Data p) (x : GPlan p) (hq : action (read a) x) :
    ∀ᵐ w ∂a.μ, ∀ n, (read a).uniformDraw w n ≠
       (read a).link ((read a).intercept + (read a).slope * x.quoted w n) := by
  rw [ae_all_iff]
  intro n
  obtain ⟨r,hr⟩ := code _ _ hq n
  have h : ∀ᵐ w ∂a.μ, ∀ i, (read a).uniformDraw w n ≠
       (read a).link ((read a).intercept + (read a).slope * r i) :=
    ae_all_iff.mpr (fun _ => a.noAtom n _)
  refine h.mono (fun w hw => ?_)
  rw [hr w]
  exact hw _
theorem actionOf (d : GInput p) (ha : (gold p).accepts d) (h : Law d)
    (x : GPlan p) (hx : (submitted p).feasible d x) : action d x := by
  intro w t
  have m := ha.2.1
  have dec : ∃ k : Nat, ∃ j : Fin p.nPeriod, k*p.nPeriod + j.val = t :=
    ⟨t/p.nPeriod,⟨t%p.nPeriod,Nat.mod_lt _ m⟩,by rw [Nat.mul_comm]; exact Nat.div_add_mod t _⟩
  obtain ⟨k,j,rfl⟩ := dec
  exact (hx.2.2.1 w k j).trans (congrArg x.rule (h.maskHistory _ _ _))
theorem sound (d : GInput p) (ha : (gold p).accepts d) (h : Law d) (x : GPlan p)
    (hnt : d.almostSure (fun w => ∀ i, d.uniformDraw w i ≠ d.link (d.intercept + d.slope*x.quoted w i)))
    (hx : (submitted p).feasible d x) : (gold p).feasible d x := by
  obtain ⟨b,i,q,r,s⟩ := hx
  have m := ha.2.1
  have dec (t : Nat) : ∃ k : Nat, ∃ j : Fin p.nPeriod, k*p.nPeriod + j.val = t :=
    ⟨t/p.nPeriod,⟨t%p.nPeriod,Nat.mod_lt _ m⟩,by rw [Nat.mul_comm]; exact Nat.div_add_mod t _⟩
  have quote (w : p.Omega) (t : Nat) :
      x.quoted w t = x.rule (d.history t (fun u => if u < t then x.quoted w u else 0)
        (fun u => u < t ∧ x.sold w u)) := by
    obtain ⟨k,j,rfl⟩ := dec t
    exact (q w k j).trans (congrArg x.rule (h.maskHistory _ _ _))
  let cut := fun w t => d.link (d.intercept + d.slope*x.quoted w t)
  have nonatom : d.almostSure (fun w => ∀ i, d.uniformDraw w i ≠ cut w i) := hnt
  refine ⟨b,fun w t _ => quote w t,h.mono _ _ nonatom ?_⟩
  intro w hn k
  constructor
  · cases k.val with
    | zero => simpa using i w
    | succ n =>
      let j : Fin p.nPeriod := ⟨p.nPeriod-1,by omega⟩
      have e : j.val.succ = p.nPeriod := by dsimp [j]; omega
      have u := s w n j
      rw [if_pos e] at u
      rw [Nat.succ_mul]
      rw [← Nat.add_succ,e] at u
      exact u
  · intro j
    constructor
    · have v := hn (k.val*p.nPeriod+j.val)
      dsimp only [cut] at v
      rw [r w k.val j]
      exact and_congr_right (fun _ => ⟨fun l => lt_of_le_of_ne l v,le_of_lt⟩)
    · intro a
      have u := s w k.val j
      rw [if_neg (ne_of_lt a)] at u
      split at u
      · next e => simpa only [if_pos e] using u
      · next e => simpa only [if_neg e,Nat.sub_zero] using u

open Seasonal
theorem generated (d : GInput p) (h : Law d) (r : p.Hist → ℝ)
    (b : ∀ i, d.low ≤ r i ∧ r i ≤ d.high) :
    (submitted p).feasible d (build d r) := by
  refine ⟨b,?_,?_,?_,?_⟩
  · intro w
    change (path d r w 0).2.2 = _
    rw [path]
    simp
  · intro w k j
    generalize k*p.nPeriod+j.val = n
    dsimp only [build]
    rw [h.maskHistory n]
    conv => lhs; rw [path]
    dsimp only
    congr 2
    · funext i; by_cases hi : i < n <;> simp [hi]
  · intro w k j
    generalize k*p.nPeriod+j.val = n
    dsimp only [build]
    rw [path]
  · intro w k j
    have e : (k*p.nPeriod+j.val)%p.nPeriod = j.val := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]
    dsimp only [build]
    conv => lhs; rw [path]
    simp only [Nat.succ_pos,dif_pos,Nat.succ_sub_one,e]

theorem unique (d : GInput p) (h : Law d) (x y : GPlan p)
    (hx : (gold p).feasible d x) (hy : (gold p).feasible d y) (r : x.rule=y.rule) :
    (gold p).value d x = (gold p).value d y := by
  simp only [gold,WholeReference.model]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  apply h.congr
  refine h.mono _ _ (h.meet _ _ hx.2.2 hy.2.2) ?_
  rintro w ⟨a,b⟩
  have bound (l : Fin p.nSeason) (s : Fin p.nPeriod) :
      l.val*p.nPeriod+s.val < p.nSeason*p.nPeriod := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right p.nPeriod l.isLt)
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left s.isLt _
  have agree (t : Nat) (ht : t < p.nSeason*p.nPeriod) :
      x.quoted w t = y.quoted w t ∧ (x.sold w t ↔ y.sold w t) ∧ x.stock w t = y.stock w t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      have pr (i : Nat) (hi : i < t) := ih i hi (lt_trans hi ht)
      have p1 : (fun i => if i < t then x.quoted w i else 0) =
          (fun i => if i < t then y.quoted w i else 0) := by
        funext i; split
        · next hi => exact (pr i hi).1
        · rfl
      have p2 : (fun i => i < t ∧ x.sold w i) = (fun i => i < t ∧ y.sold w i) := by
        funext i; apply propext; by_cases hi : i < t
        · simp only [hi,true_and,(pr i hi).2.1]
        · simp [hi]
      have q : x.quoted w t = y.quoted w t := by rw [hx.2.1 w t ht,hy.2.1 w t ht,r,p1,p2]
      have mp : 0 < p.nPeriod := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.mul_zero] at ht; omega)
      let l : Fin p.nSeason := ⟨t/p.nPeriod,(Nat.div_lt_iff_lt_mul mp).mpr ht⟩
      let s : Fin p.nPeriod := ⟨t%p.nPeriod,Nat.mod_lt _ mp⟩
      have e : l.val*p.nPeriod+s.val = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t _
      have st : x.stock w t = y.stock w t := by
        by_cases f : s.val = 0
        · rw [f,Nat.add_zero] at e
          rw [← e,(a l).1,(b l).1]
        · let u : Fin p.nPeriod := ⟨s.val-1,lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩
          have ue : u.val+1 = s.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero f)
          have i : u.val+1 < p.nPeriod := by rw [ue]; exact s.isLt
          have ee : l.val*p.nPeriod+u.val+1=t := by rw [Nat.add_assoc,ue,e]
          have past := pr (l.val*p.nPeriod+u.val) (by omega)
          rw [← ee,((a l).2 u).2 i,((b l).2 u).2 i,past.2.2,past.2.1]
      have u := ((a l).2 s).1
      have v := ((b l).2 s).1
      rw [e] at u v
      exact ⟨q,by rw [u,v,q,st],st⟩
  have same := agree _ (bound k j)
  rw [same.1,same.2.1]


def income (x : GPlan p) (i : ℕ) (w : p.Omega) : ℝ :=
    if x.sold w i then x.quoted w i else 0
theorem price (a : Data p) (ha : (gold p).accepts (read a)) (x : GPlan p)
    (hx : (submitted p).feasible (read a) x) :
    (submitted p).value (read a) x = (gold p).value (read a) x := by
  let d := read a
  letI := a.prob
  have quote := actionOf d ha (laws a) x hx
  have m := ha.2.1
  have dec (t : Nat) : ∃ k : Nat, ∃ j : Fin p.nPeriod, k*p.nPeriod + j.val = t :=
    ⟨t/p.nPeriod,⟨t%p.nPeriod,Nat.mod_lt _ m⟩,by rw [Nat.mul_comm]; exact Nat.div_add_mod t _⟩
  have mq (n : ℕ) (hs : ∀ j, j < n → MeasurableSet {w | x.sold w j}) :
      Measurable (fun w => x.quoted w n) ∧
      Measurable (fun w => d.link (d.intercept+d.slope * x.quoted w n)) := by
    obtain ⟨r,hr⟩ := code d x quote n
    have mf : Measurable (prior x n) := by
      apply measurable_pi_lambda
      intro i
      exact Measurable.ite (hs i.val i.isLt) measurable_const measurable_const
    simp only [hr]
    exact ⟨(measurable_of_countable r).comp mf,
       (measurable_of_countable (fun z => d.link (d.intercept+d.slope*r z))).comp mf⟩
  have hist (n : ℕ) : Measurable (fun w => x.stock w n) ∧
      ∀ j, j < n → MeasurableSet {w | x.sold w j} := by
    induction n with
    | zero =>
      simp only [hx.2.1]
      exact ⟨measurable_const,fun i h => (Nat.not_lt_zero i h).elim⟩
    | succ n ih =>
      obtain ⟨k,j,e⟩ := dec n
      have s := fun w => hx.2.2.2.1 w k j
      have r := fun w => hx.2.2.2.2 w k j
      rw [e] at s r
      have hs : MeasurableSet {w | x.sold w n} := by
        simp only [s,Set.setOf_and]
        exact (measurableSet_lt measurable_const ih.1).inter
          (measurableSet_le (a.measurable n) (mq n ih.2).2)
      constructor
      · simp only [r]
        by_cases h : j.val.succ = p.nPeriod
        · simp only [if_pos h]; exact measurable_const
        · simp only [if_neg h]
          exact Measurable.ite hs ((measurable_of_countable (fun v : ℕ => v-1)).comp ih.1) ih.1
      · intro i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|l
        · exact ih.2 _ l
        · exact l.symm ▸ hs
  have good (n : ℕ) : Integrable (income x n) a.μ := by
    have hm : Measurable (income x n) :=
      Measurable.ite ((hist (n+1)).2 n (Nat.lt_succ_self n))
        (mq n (hist n).2).1 measurable_const
    refine (integrable_const d.high).mono' hm.aestronglyMeasurable ?_
    apply Filter.eventually_of_forall
    intro w
    have h : d.low ≤ x.quoted w n ∧ x.quoted w n ≤ d.high := by rw [quote w n]; exact hx.1 _
    have hlo : 0 < d.low := ha.2.2.2.1
    rw [Real.norm_eq_abs]
    dsimp only [income]
    split
    · rw [abs_of_nonneg (hlo.le.trans h.1)]
      exact h.2
    · rw [abs_zero]
      exact hlo.le.trans (h.1.trans h.2)
  exact (integral_finset_sum (μ:=a.μ) (f:=fun i : Fin (p.nSeason*p.nPeriod) => income x i.val)
    Finset.univ (fun _ _ => good _)).trans
      (Seasonal.blocks p.nSeason p.nPeriod (fun i => d.expect (income x i)))

def interpreted (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p)) :
    ModelJudge.Model (Data p) (p.Hist → ℝ) (GValue p) where
  Raw a := m.Raw (read a)
  accepts a := m.accepts (read a)
  feasible a := m.feasible (read a)
  observe a x := (m.observe (read a) x).rule
  value a := m.value (read a)
  sense := m.sense

theorem result (p : GParam) [MeasurableSpace p.Omega] :
    PlanGraph.Equivalent (interpreted (gold p)) (interpreted (submitted p)) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro a ha x hx
    let z := Seasonal.build (read a) x.rule
    have f := R15.generated (read a) (laws a) x.rule hx.1
    have ht := noTie a z (actionOf _ ha (laws a) _ f)
    have hs := R15.sound _ ha (laws a) z ht f
    exact ⟨z,f,rfl,(R15.price a ha z f).trans (R15.unique _ (laws a) z x hs hx rfl)⟩
  · intro a ha x hx
    have ht := noTie a x (actionOf _ ha (laws a) _ hx)
    exact ⟨x,R15.sound _ ha (laws a) x ht hx,rfl,(R15.price a ha x hx).symm⟩
end R15
end
#print axioms R15.result
#check R15.result
