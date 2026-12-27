/- Convert the closed syntax of a submitted history kernel and its trajectory law.
   Nat.rec is the public language's structural fold. In particular no finite
   truncation of a reward stream or restriction to stationary kernels occurs. -/
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace Clock40
open WholeReference ViaP0059 MeasureTheory
open scoped BigOperators
noncomputable section
variable {p : Parameter} {n : ℕ}
def stock (h : Past p n) : ℕ → Count p := Nat.rec (motive := fun _ => Count p)
  (fun _ => 0) (fun m x => if hm : m < n then
    Aliases.remaining (Aliases.changed x (h ⟨m,hm⟩).1.2) (h ⟨m,hm⟩).2 else x)
def stockPath (ω : Path p) : ℕ → Count p := Nat.rec (motive := fun _ => Count p)
  (fun _ => 0) (fun m x => Aliases.remaining (Aliases.changed x (ω m).1.2) (ω m).2)
def recorded (h : Past p n) : Record p n :=
  (fun i => clock h (i.val+1), tags h, fun i => Aliases.changed (stock h i.val) (h i).1.2)
def request (h : View p n) : Current p n :=
  (recorded h.1, clock h.1 n + h.2.1,h.2.2,Aliases.changed (stock h.1 n) h.2.2)
theorem stock_eq (h : Past p n) (k : ℕ) : stock h k = people (tags h) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [people]
    change (if hk : k < n then Aliases.remaining (Aliases.changed (stock h k) (h ⟨k,hk⟩).1.2)
            (h ⟨k,hk⟩).2 else stock h k) = _
    rw [ih]; rfl
theorem stockPath_eq (ω : Path p) (k : ℕ) : stockPath ω k = Aliases.after ω k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Aliases.remaining (Aliases.changed (stockPath ω k) (ω k).1.2) (ω k).2 = _
    rw [ih, Aliases.afterSucc]
theorem recorded_eq (h : Past p n) : recorded h = packed h := by
  simp only [recorded,stock_eq,packed]
theorem request_eq (h : View p n) : request h = encode h := by
  simp only [request,recorded_eq,stock_eq,encode]

def rules (d : WholeReference.Input p) (r : PaperRun p) : Prop :=
  IsProbabilityMeasure r.law ∧
  (∀ n a, Measurable (fun h : Current p n => r.policy n h a)) ∧
  (∀ n (h : Current p n), supported h.2.2.2 (r.policy n h)) ∧
  (∀ᵐ ω ∂r.law, (∀ n, 0 < (ω n).1.1 ∧ Aliases.admissible (request (viewAt ω n)).2.2.2 (ω n).2) ∧
     ∀ t : ℝ, ∃ n, t < (request (viewAt ω n)).2.1) ∧
  (∀ n (H : Set (Record p n)), MeasurableSet H → ∀ z : ℝ, 0 ≤ z → ∀ tag : I p × Bool,
    (r.law {ω | recorded (Aliases.history ω n) ∈ H ∧ z < (ω n).1.1 ∧ (ω n).1.2 = tag}).toReal =
    ∫ ω in {ω | recorded (Aliases.history ω n) ∈ H}, Real.exp (-(Aliases.totalRate d (stockPath ω n))*z) *
      Aliases.rate d (stockPath ω n) tag / Aliases.totalRate d (stockPath ω n) ∂r.law) ∧
  (∀ n (H : Set (Current p n)), MeasurableSet H → ∀ a : Action p,
    (r.law {ω | request (viewAt ω n) ∈ H ∧ (ω n).2 = a}).toReal =
    ∫ ω in {ω | request (viewAt ω n) ∈ H}, r.policy n (request (viewAt ω n)) a ∂r.law)
def flatten (d : WholeReference.Input p) (r : PaperRun p) : (submitted p).Raw d := (r.policy,r.law)
theorem rows (d : WholeReference.Input p) (r : PaperRun p) :
    (submitted p).feasible d (flatten d r) ↔ rawRules d r := by
  change rules d r ↔ rawRules d r
  simp only [rules,rawRules,stockPath_eq,recorded_eq,request_eq]
theorem kernel (d : WholeReference.Input p) (r : PaperRun p) :
    (submitted p).observe d (flatten d r) = (compress r).policy := by
  change Plan.mk (fun n h e => r.policy n (request (h,e))) = _
  simp only [request_eq,compress]
theorem longRun (d : WholeReference.Input p) (r : PaperRun p) :
    (submitted p).value d (flatten d r) = (WholeReference.model p).value d (compress r) := by
  exact exactGain d r
theorem whole (p : Parameter) : PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  apply throughPaper p (submitted p)
  · rfl
  · intro d hd r hr
    exact ⟨flatten d r, (rows d r).mpr hr, kernel d r, rfl⟩
  · intro d hd x hx
    let r : PaperRun p := ⟨x.1,x.2⟩
    exact ⟨r,(rows d r).mp hx,(kernel d r).symm,rfl⟩
/- The manuscript records only positive times and upper-triangular actions.
   The product encoding permits other records. Complete the policy there by
   the empty action and prove equivalence for the original policy domain.
   No constraint is imposed on an original decision at an admissible record. -/
open Classical
attribute [local instance] Classical.propDecidable

def legitimate (p : Parameter) (n : ℕ) : Set (Current p n) :=
  {u | 0 < u.2.1 ∧ ∀ j, 0 < u.1.1 j ∧ ∀ a b, b < a → (u.1.2.1 j).2 a b = 0}

theorem legitMeas (p : Parameter) (n : ℕ) : MeasurableSet (legitimate p n) := by
  simp only [legitimate, Set.setOf_and, Set.setOf_forall]
  refine (measurableSet_lt measurable_const measurable_snd.fst).inter
    (MeasurableSet.iInter fun j => ?_)
  refine (measurableSet_lt measurable_const
    ((measurable_pi_apply j).comp measurable_fst.fst)).inter ?_
  let A : Set (DiscretePast p n) := {x | ∀ a b, b < a → (x j).2 a b = 0}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  simpa only [A,Set.setOf_forall,Set.preimage_iInter] using
    (show Measurable (fun x : Current p n => x.1.2.1) from measurable_fst.snd.fst) hA

theorem occurs (ω : Path p)
    (h : ∀ k, 0 < (ω k).1.1 ∧ Aliases.admissible (encode (viewAt ω k)).2.2.2 (ω k).2)
    (n : ℕ) : encode (viewAt ω n) ∈ legitimate p n := by
  have pos (k : ℕ) : 0 < (encode (viewAt ω k)).2.1 := by
    rw [realClock,Aliases.epoch,Finset.sum_range_succ]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => (h j).1.le) (h k).1
  refine ⟨pos n, fun j => ⟨?_,(h j.val).2.2⟩⟩
  change 0 < clock (Aliases.history ω n) (j.val + 1)
  rw [nextClock]
  apply add_pos_of_nonneg_of_pos _ (h j.val).1
  apply Finset.sum_nonneg
  intro l _
  exact ite_nonneg (h l.val).1.le le_rfl


/- The conditional law is specified by waiting-time density times the
   competing-mark probability. Its integral over each positive tail is
   the expression in the submitted and public cylinder equations. -/
def densityTail (Q q z : ℝ) : ℝ :=
  ∫ s in Set.Ioi z, Q * Real.exp (-Q * s) * (q / Q)
theorem density (Q q z : ℝ) (hQ : 0 < Q) :
    densityTail Q q z = Real.exp (-Q*z) * q / Q := by
  have h := integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x)) z hQ
  rw [integral_exp_neg_Ioi,smul_eq_mul] at h
  simp only [densityTail, neg_mul, integral_mul_right, integral_mul_left, h]
  rw [← mul_assoc, mul_inv_cancel hQ.ne', one_mul, mul_div_assoc]
theorem ratePos (d : WholeReference.Input p) (hd : (WholeReference.model p).accepts d)
    (y : Count p) : 0 < Aliases.totalRate d y := by
  refine Finset.sum_pos ?_ ⟨⟨0, hd.1⟩, Finset.mem_univ _⟩
  intro i _
  exact add_pos_of_pos_of_nonneg (hd.2.1 i).1
    (mul_nonneg (hd.2.1 i).2.le (Nat.cast_nonneg _))
def sourceRules (d : WholeReference.Input p) (r : PaperRun p) : Prop :=
  IsProbabilityMeasure r.law ∧
  (∀ n a, Measurable (fun h : legitimate p n => r.policy n h.val a)) ∧
  (∀ n (h : Current p n), h ∈ legitimate p n → supported h.2.2.2 (r.policy n h)) ∧
  (∀ᵐ ω ∂r.law, (∀ n, 0 < (ω n).1.1 ∧ Aliases.admissible (encode (viewAt ω n)).2.2.2 (ω n).2) ∧
     ∀ t : ℝ, ∃ n, t < (encode (viewAt ω n)).2.1) ∧
  (∀ n (H : Set (Record p n)), MeasurableSet H → ∀ z : ℝ, 0 ≤ z → ∀ tag : I p × Bool,
    (r.law {ω | packed (Aliases.history ω n) ∈ H ∧ z < (ω n).1.1 ∧ (ω n).1.2 = tag}).toReal =
    ∫ ω in {ω | packed (Aliases.history ω n) ∈ H}, densityTail (Aliases.totalRate d (Aliases.after ω n))
      (Aliases.rate d (Aliases.after ω n) tag) z ∂r.law) ∧
  (∀ n (H : Set (Current p n)), MeasurableSet H → ∀ a : Action p,
    (r.law {ω | encode (viewAt ω n) ∈ H ∧ (ω n).2 = a}).toReal =
    ∫ ω in {ω | encode (viewAt ω n) ∈ H}, r.policy n (encode (viewAt ω n)) a ∂r.law)

def extend (r : PaperRun p) : PaperRun p :=
  ⟨fun n u => if u ∈ legitimate p n then r.policy n u else zeroMass p, r.law⟩
theorem totalize (d : WholeReference.Input p) (hd : (WholeReference.model p).accepts d)
    (r : PaperRun p) (hr : sourceRules d r) :
    (submitted p).feasible d (flatten d (extend r)) ∧
    (∀ n u, u ∈ legitimate p n → (extend r).policy n u = r.policy n u) ∧
    (extend r).law = r.law ∧
    (submitted p).value d (flatten d (extend r)) = (raw p).value d r := by
  refine ⟨(rows d _).mpr ?_,fun n u hu => if_pos hu,rfl,rfl⟩
  rcases hr with ⟨pr,mb,sa,ae,ev,ac⟩
  simp only [density _ _ _ (ratePos d hd _)] at ev
  refine ⟨pr,?_,?_,ae,ev,?_⟩
  · intro n a
    apply measurable_of_restrict_of_restrict_compl (legitMeas p n)
    · have fx : (legitimate p n).restrict (fun h => (extend r).policy n h a) =
          (fun u => r.policy n u.val a) := by
        funext u
        simp only [Set.restrict,extend, if_pos u.property]
      rw [fx]; exact mb n a
    · have fx : (legitimate p n)ᶜ.restrict (fun h => (extend r).policy n h a) =
          (fun _ => zeroMass p a) := by
        funext u
        simp only [Set.restrict,extend, if_neg (show u.val ∉ legitimate p n from u.property)]
      rw [fx]; exact measurable_const
  · intro n u
    by_cases hu : u ∈ legitimate p n
    · simpa only [extend,if_pos hu] using sa n u hu
    · simpa only [extend,if_neg hu] using zeroSupport u.2.2.2
  · intro n H hH a
    refine (ac n H hH a).trans ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae ae] with ω hw
    simp only [extend, if_pos (occurs ω hw.1 n)]

theorem restrict (d : WholeReference.Input p) (hd : (WholeReference.model p).accepts d)
    (r : PaperRun p)
    (h : (submitted p).feasible d (flatten d r)) : sourceRules d r := by
  rcases (rows d r).mp h with ⟨pr,mb,sa,ae,ev,ac⟩
  refine ⟨pr,fun n a => (mb n a).comp measurable_subtype_coe,fun n u _ => sa n u,ae,?_,ac⟩
  simp only [density _ _ _ (ratePos d hd _)]
  exact ev

theorem lawGraph (d : WholeReference.Input p) (hd : (WholeReference.model p).accepts d)
    (P : Measure (Path p)) (π : (n : ℕ) → Current p n → Action p → ℝ) (v : ℝ) :
    (∃ r : PaperRun p, sourceRules d r ∧ r.law = P ∧
      (∀ n u, u ∈ legitimate p n → r.policy n u = π n u) ∧ (raw p).value d r = v) ↔
    (∃ x : (submitted p).Raw d, (submitted p).feasible d x ∧ x.2 = P ∧
      (∀ n u, u ∈ legitimate p n → x.1 n u = π n u) ∧ (submitted p).value d x = v) := by
  constructor
  · rintro ⟨r,hr,hP,hπ,hv⟩
    obtain ⟨ok,act,law,price⟩ := totalize d hd r hr
    exact ⟨flatten d (extend r),ok,law.trans hP,
      fun n u hu => (act n u hu).trans (hπ n u hu),price.trans hv⟩
  · rintro ⟨x,hx,hP,hπ,hv⟩
    exact ⟨⟨x.1,x.2⟩,restrict d hd _ hx,hP,hπ,hv⟩

theorem calendar (d : WholeReference.Input p) (x : (submitted p).Raw d)
    (hx : (submitted p).feasible d x) :
    ∀ᵐ ω ∂x.2, (∀ n i, (ω n).1.2 = (i,false) → 1 ≤ stockPath ω n i) ∧
      (∀ n, n ≤ 2 * Calendar.arrivals ω n) ∧
      Filter.Tendsto (Aliases.epoch ω) Filter.atTop Filter.atTop := by
  let r : PaperRun p := ⟨x.1,x.2⟩
  have hy := backward d r ((rows d r).mp hx)
  change ∀ᵐ ω ∂(compress r).law, _
  filter_upwards [noEmptyDeparture d _ hy,hy.2.2.2.1] with ω legal live
  refine ⟨?_,fun n => (Nat.le_add_right _ _).trans (Calendar.census ω legal n),?_⟩
  · simp only [stockPath_eq]; exact legal
  · have step : StrictMono (Aliases.epoch ω) := by
      apply strictMono_nat_of_lt_succ
      intro n
      change _ < ∑ k ∈ Finset.range ((n+1)+1), (ω k).1.1
      rw [Finset.sum_range_succ]
      exact lt_add_of_pos_right _ (live.1 (n+1)).1
    refine Filter.tendsto_atTop.2 fun t => ?_
    obtain ⟨n,hn⟩ := live.2 t
    filter_upwards [Filter.eventually_ge_atTop n] with k hk
    exact hn.le.trans (step.monotone hk)

end
end Clock40
#print axioms Clock40.rows
#print axioms Clock40.kernel
#print axioms Clock40.longRun
#print axioms Clock40.whole
#print axioms Clock40.totalize
#print axioms Clock40.restrict
#print axioms Clock40.density
#print axioms Clock40.lawGraph
#print axioms Clock40.calendar
