namespace Pipeline
open PipelineInitializationScopes MeasureTheory
open scoped ENNReal Classical
variable {p : GParam}
def valid (s : State p) : Prop := 0 ≤ s.1 ∧ ∀ i, 0 ≤ s.2 i
def net (s : State p) (z : ℝ) := s.1+(if h : 0<p.lead then s.2 ⟨0,h⟩ else 0)-z
def step (s : State p) (q z : ℝ) : State p :=
  (max (net s z) 0, fun i => if h : i.val+1<p.lead then s.2 ⟨i.val+1,h⟩ else q)
def bill (d : Input p) (s : State p) (t : Nat) (z : ℝ) : ℝ≥0∞ :=
  if t<p.lead then 0 else ENNReal.ofReal (d.holding*max (net s z) 0+d.lost*max (-net s z) 0)
def tail (d : Input p) (u : Policy p) : Nat → Nat → State p → ℝ≥0∞
  | 0, _, _ => 0
  | n+1, t, s =>
    let afterOrder := fun q : ℝ => ∫⁻ z, bill d s t z + tail d u n (t+1) (step s q z) ∂d.demand
    if h : t<p.horizon then ∫⁻ q, afterOrder q ∂(u.orders ⟨t,h⟩ s) else afterOrder 0
def root (p : GParam) : State p := (0,fun _ => 0)
theorem inductionTail (d : GInput p) (u : GPlan p) (f : Nat → Nat → State p → ℝ≥0∞)
    (zero : ∀ t s, f 0 t s = 0)
    (stepEq : ∀ n t s, f (n+1) t s =
       let afterOrder := fun q : ℝ => ∫⁻ z, bill d s t z + f n (t+1) (step s q z) ∂d.demand
       if h : t<p.horizon then ∫⁻ q, afterOrder q ∂(u.orders ⟨t,h⟩ s) else afterOrder 0) :
    f (p.horizon+p.lead) 0 (root p) = tail d u (p.horizon+p.lead) 0 (root p) := by
  suffices f = tail d u by rw [this]
  funext n t s
  induction n generalizing t s with
  | zero => rw [zero,tail]
  | succ n ih =>
    rw [stepEq,tail]
    simp only [ih]
theorem formula (d : GInput p) (u : GPlan p) :
    (gold p).value d u = tail d u (p.horizon+p.lead) 0 (root p) := by
  unfold gold WholeReference.model PipelineInitializationScopes.model
  dsimp only
  apply inductionTail
  · exact fun _ _ => rfl
  · exact fun _ _ _ => rfl
def complete (x : GPlan p) : GPlan p :=
  ⟨fun t s => if valid s then x.orders t s else Measure.dirac 0⟩
def table (d : GInput p) (x : GPlan p) (t : Fin p.horizon.succ) :=
  tail d x ((p.horizon-t.val)+1) t.val
def stock (d : GInput p) : GInput p := {d with first := root p}
theorem support (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (μ {x | x < 0}).toReal = 0 ↔ ∀ᵐ q ∂μ, 0 ≤ q := by
  rw [ae_iff]
  simp only [not_le,ENNReal.toReal_eq_zero_iff,measure_ne_top,or_false]
theorem full (d : GInput p) (x : GPlan p)
    (h : (gold p).feasible d x) (t : Fin p.horizon) (s : State p) :
    IsProbabilityMeasure (x.orders t s) ∧ ∀ᵐ q ∂(x.orders t s), 0 ≤ q := (h t).2 s

theorem good : MeasurableSet {s : State p | valid s} := by
  unfold valid
  rw [Set.setOf_and,Set.setOf_forall]
  refine (measurableSet_le measurable_const measurable_fst).inter (MeasurableSet.iInter ?_)
  intro i
  refine measurableSet_le measurable_const ?_
  have m : Measurable (fun s : State p => s.2) := measurable_snd
  simpa only [Function.comp_def] using (measurable_pi_apply i).comp m

/-- Probability kernels on the real line are measurable if their CDFs are
measurable at every threshold. -/
def CdfLaw (p : GParam) : Prop :=
  ∀ f : State p → Measure ℝ, (∀ s, IsProbabilityMeasure (f s)) →
    (∀ a, Measurable (fun s => (f s (Set.Iic a)).toReal)) →
    ∀ A : Set ℝ, MeasurableSet A → Measurable (fun s => f s A)

theorem below (d : GInput p) (x : GPlan p) (hp : p.lead = 1) (hh : 0 < p.horizon) :
    table d x (Fin.last p.horizon) =
      fun s => ∫⁻ z, ENNReal.ofReal (d.holding*max (net s z) 0 + d.lost*max (-net s z) 0) ∂d.demand := by
  funext s
  simp [table,tail,bill,hp,hh.ne']

theorem recur (d : GInput p) (x : GPlan p) (hp : p.lead = 1) (t : Fin p.horizon) (s : State p) :
    table d x t.castSucc s =
    ∫⁻ q, ∫⁻ z, (if t.val = 0 then 0 else
      ENNReal.ofReal (d.holding*max (net s z) 0+d.lost*max (-net s z) 0)) +
      table d x t.succ (max (net s z) 0,fun _ => q) ∂d.demand ∂x.orders t s := by
  change tail d x (p.horizon - t.val + 1) t.val s = _
  rw [tail,dif_pos t.isLt]
  have m : p.horizon - t.val = p.horizon - t.succ.val + 1 := by
    simp only [Fin.val_succ]; omega
  have e (q z : ℝ) : step s q z = (max (net s z) 0,fun _ => q) := by
    unfold step
    congr 1
    funext i
    exact dif_neg (by omega)
  simp only [bill,show t.val < p.lead ↔ t.val = 0 by omega,e]
  rw [m]
  rfl

theorem forward (d : GInput p) (ha : (gold p).accepts d) (x : GPlan p)
    (hx : (gold p).feasible d x) : (submitted p).feasible (stock d) (x,table d x) := by
  have hp := ha.2.1
  refine ⟨?_,?_,?_⟩
  · intro t
    constructor
    · intro s _
      haveI := (full d x hx t s).1
      exact ⟨this,(support _).mpr (full d x hx t s).2⟩
    · intro a
      have m : Measurable (fun s => (x.orders t s (Set.Iic a)).toReal) :=
        ((hx t).1 _ measurableSet_Iic).ennreal_toReal
      exact Measurable.ite good m measurable_const
  · intro s _
    exact congrFun (below d x hp (lt_trans ha.1.1 ha.1.2.1)) s
  · exact fun t s _ => recur d x hp t s

theorem back (law : CdfLaw p) (d : GInput p) (x : (submitted p).Raw (stock d))
    (hx : (submitted p).feasible (stock d) x) : (gold p).feasible d (complete x.1) := by
  intro t
  have prob (s : State p) : IsProbabilityMeasure ((complete x.1).orders t s) ∧
      ∀ᵐ q ∂((complete x.1).orders t s), 0 ≤ q := by
    dsimp only [complete]
    split
    · next h =>
        obtain ⟨u,v⟩ := (hx.1 t).1 s h
        haveI := u
        exact ⟨u,(support _).mp v⟩
    · exact ⟨inferInstance,by simp [ae_dirac_eq]⟩
  refine ⟨law _ (fun s => (prob s).1) ?_,prob⟩
  intro a
  let f := fun s : State p => if valid s then (x.1.orders t s (Set.Iic a)).toReal else 0
  have m : Measurable f := by
    convert (hx.1 t).2 a using 1
    funext s
    by_cases hs : valid s
    · exact (if_pos hs).trans (if_pos (show s.1 ≥ 0 ∧ ∀ i, s.2 i ≥ 0 from hs)).symm
    · exact (if_neg hs).trans (if_neg (show ¬ (s.1 ≥ 0 ∧ ∀ i, s.2 i ≥ 0) from hs)).symm
  have c : Measurable (fun _ : State p => (Measure.dirac (0:ℝ) (Set.Iic a)).toReal) := measurable_const
  have b : Measurable (fun s => if valid s then f s else (Measure.dirac (0:ℝ) (Set.Iic a)).toReal) :=
    Measurable.ite good m c
  convert b using 1
  funext s
  by_cases h : valid s <;> simp [complete,h,f]

theorem same (d : GInput p) (ha : (gold p).accepts d) (x : (submitted p).Raw (stock d))
    (hx : (submitted p).feasible (stock d) x) (t : Fin p.horizon.succ) (s : State p)
    (hs : valid s) : x.2 t s = table d (complete x.1) t s := by
  induction t using Fin.reverseInduction generalizing s with
  | last =>
    rw [below d _ ha.2.1 (lt_trans ha.1.1 ha.1.2.1)]
    exact hx.2.1 s hs
  | cast t ih =>
    rw [recur d _ ha.2.1,hx.2.2 t s hs]
    have e : (complete x.1).orders t s = x.1.orders t s := if_pos hs
    rw [e]
    obtain ⟨u,v⟩ := (hx.1 t).1 s hs
    haveI := u
    apply lintegral_congr_ae
    apply ((support _).mp v).mono
    intro q hq
    apply lintegral_congr_ae
    apply Filter.eventually_of_forall
    intro z
    exact congrArg (_ + ·) (ih (max (net s z) 0,fun _ => q) ⟨le_max_right _ _,fun _ => hq⟩)

theorem start (d : GInput p) (ha : (gold p).accepts d) (x : GPlan p) :
    (gold p).value d x = table d x 0 (root p) := by
  rw [formula]
  simp only [table,Fin.val_zero,Nat.sub_zero,ha.2.1]
theorem idem (x : GPlan p) : complete (complete x) = complete x := by
  unfold complete
  congr 1
  funext t s
  split <;> simp_all
end Pipeline
open Pipeline
theorem effective (p : GParam) (law : CdfLaw p) : PlanGraph.Equivalent
    {gold p with observe := fun d x => complete ((gold p).observe d x)}
    {submitted p with
      Raw := fun d => (submitted p).Raw (stock d)
      feasible := fun d => (submitted p).feasible (stock d)
      observe := fun d x => complete ((submitted p).observe (stock d) x)
      value := fun d => (submitted p).value (stock d)} := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x hx
    exact ⟨_,forward d h x hx,rfl,(start d h x).symm⟩
  · intro d h x hx
    exact ⟨_,back law d x hx,idem _,(start d h _).trans
      (same d h x hx 0 (root p) ⟨le_rfl,fun _ => le_rfl⟩).symm⟩
end
#print axioms effective
