import PlanGraph
import Submission
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace IdleRate
open WholeReference PlanGraph Classical MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {p : Parameter} {d : Input p}
abbrev Job (p : Parameter) := Fin p.nJob
abbrev Resource (p : Parameter) := Fin p.nResource
def busy (d : Input p) (x : Plan p) (w : p.Omega) (i : Resource p) (t : ℝ) :=
  ∑ j, if d.needs i j then x.service j w t else 0
def idle (d : Input p) (x : Plan p) (w : p.Omega) (i : Resource p) (t : ℝ) :=
  t - busy d x w i t
def amount (d : Input p) (x : Plan p) (w : p.Omega) (j : Job p) (t : ℝ) :=
  d.initial j w + d.arrivals j w t - d.completions j w (x.service j w t)
def queue (d : Input p) (x : Plan p) (w : p.Omega) (i : Resource p) (t : ℝ) :=
  ∑ j, if d.needs i j then amount d x w j t else 0
def flag (d : Input p) (x : Plan p) (w : p.Omega) (i : Resource p) (t : ℝ) :=
  if queue d x w i (max 0 t) = 0 then (1:ℝ) else 0
-- Renewal counts include the event at t. Only nonnegative arguments are used.
def Count (f : ℝ → ℤ) := MonotoneOn f (Ici 0) ∧ ∀ t, 0 ≤ t → ContinuousWithinAt f (Ici t) t
structure Law (d : Input p) : Prop where
  path : ∀ f, d.continuousPath f ↔ ContinuousOn f (Ici 0)
  arrivals : ∀ j w, Count (d.arrivals j w)
  completions : ∀ j w, Count (d.completions j w)
  integrate : ∀ f, d.integral f = ∫ t in Ici 0, f t
def Service (d : Input p) (x : Plan p) :=
  ∀ (w : p.Omega) (j : Job p), x.service j w 0 = 0 ∧ d.continuousPath (x.service j w) ∧
    ∀ s t, 0 ≤ s ∧ s ≤ t → x.service j w s ≤ x.service j w t
variable {x : Plan p}
theorem lower (hs : Service d x) (w : p.Omega) (j : Job p) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ x.service j w t := by
  simpa only [(hs w j).1] using (hs w j).2.2 0 t ⟨le_rfl,ht⟩
theorem flagMeas (h : Law d) (hs : Service d x) (w : p.Omega) (i : Resource p) :
    Measurable (flag d x w i) := by
  have hm : Measurable (fun t => queue d x w i (max 0 t)) := by
    unfold queue
    refine Finset.measurable_sum _ (fun j _ => ?_)
    by_cases hj : d.needs i j
    · simp only [if_pos hj,amount]
      have ha : Monotone (fun t : ℝ => d.arrivals j w (max 0 t)) := fun a b hab =>
        (h.arrivals j w).1 (le_max_left (0:ℝ) a) (le_max_left (0:ℝ) b) (max_le_max le_rfl hab)
      have hc : Monotone (fun t : ℝ => d.completions j w (x.service j w (max 0 t))) :=
        fun _a _b hab => (h.completions j w).1 (lower hs w j _ (le_max_left _ _))
          (lower hs w j _ (le_max_left _ _)) ((hs w j).2.2 _ _ ⟨le_max_left _ _,max_le_max le_rfl hab⟩)
      exact (measurable_const.add ha.measurable).sub hc.measurable
    · simp only [if_neg hj]
      exact measurable_const
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const measurable_const
theorem stationary (h : Law d) (hs : Service d x) (w : p.Omega) (i : Resource p)
    (t : ℝ) (ht : 0 ≤ t) : ∀ᶠ u in 𝓝[Ioi t] t, flag d x w i u = flag d x w i t := by
  have job : ∀ᶠ u in 𝓝[Ioi t] t, ∀ j, amount d x w j u = amount d x w j t := by
    rw [eventually_all]
    intro j
    have h1 := ((h.arrivals j w).2 t ht).mono (Ioi_subset_Ici_self (a := t))
    have h2 := ((h.completions j w).2 _ (lower hs w j t ht)).comp
      (((h.path _).mp (hs w j).2.1) t ht |>.mono (show Ioi t ⊆ Ici 0 from
        fun _ hu => ht.trans (le_of_lt hu)))
      (fun _ hu => (hs w j).2.2 _ _ ⟨ht,le_of_lt hu⟩)
    have hc : ContinuousWithinAt (amount d x w j) (Ioi t) t :=
      (continuousWithinAt_const.add h1).sub h2
    exact hc ((isOpen_discrete {amount d x w j t}).mem_nhds (mem_singleton _))
  filter_upwards [job,self_mem_nhdsWithin] with u hu hut
  have eq : queue d x w i u = queue d x w i t := by simp only [queue,hu]
  simp only [flag,max_eq_right ht,max_eq_right (ht.trans (le_of_lt hut)),eq]
theorem calculus (f b : ℝ → ℝ) (hb : Measurable b) (bounded : ∀ t, b t = 0 ∨ b t = 1)
    (stable : ∀ t, 0 ≤ t → ∀ᶠ u in 𝓝[Ioi t] t, b u = b t)
    (hf : ContinuousOn f (Ici 0)) (h0 : f 0 = 0) :
    (∀ t, 0 ≤ t → HasDerivWithinAt f (b t) (Ioi t) t) ↔
      (∀ t, 0 ≤ t → f t = ∫ u in (0:ℝ)..t, b u) := by
  have integrable (t : ℝ) : IntervalIntegrable b volume 0 t := by
    refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun hb.aestronglyMeasurable
      (eventually_of_forall (fun u => ?_))
    rcases bounded u with hu|hu <;> simp [hu]
  constructor
  · intro h t ht
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht (hf.mono Icc_subset_Ici_self)
       (fun u hu => h u hu.1.le) (integrable t),h0,sub_zero]
  · intro h t ht
    have hc : ContinuousWithinAt b (Ioi t) t := by
      apply continuousWithinAt_const.congr_of_eventuallyEq (stable t ht) rfl
    have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici t) (integrable t)
      hb.stronglyMeasurable.stronglyMeasurableAtFilter hc
    exact (hd.mono Ioi_subset_Ici_self).congr (fun _ hu => h _ (ht.trans (le_of_lt hu))) (h t ht)
theorem integrate (h : Law d) (x : Plan p) (w : p.Omega) (i : Resource p) (t : ℝ)
    (ht : 0 ≤ t) :
    d.integral (fun u => if 0 ≤ u ∧ u ≤ t then (if queue d x w i u = 0 then 1 else 0) else 0) =
      ∫ u in (0:ℝ)..t, flag d x w i u := by
  have eq : (fun u => if 0 ≤ u ∧ u ≤ t then (if queue d x w i u = 0 then (1:ℝ) else 0) else 0) =
      (Icc 0 t).indicator (flag d x w i) := by
    funext u
    by_cases hu : 0 ≤ u ∧ u ≤ t
    · rw [if_pos hu,indicator_of_mem (show u ∈ Icc 0 t from hu)]
      simp [flag,max_eq_right hu.1]
    · exact (if_neg hu).trans (indicator_of_not_mem (show u ∉ Icc 0 t from hu) _).symm
  rw [eq,h.integrate,setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right Icc_subset_Ici_self,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le ht]
def Base (d : Input p) (x : Plan p) :=
  (∀ j t, 0 ≤ t → d.measurable (fun w => x.service j w t)) ∧ Service d x ∧
  (∀ w i, idle d x w i 0 = 0 ∧ d.continuousPath (idle d x w i) ∧
     ∀ s t, 0 ≤ s ∧ s ≤ t → idle d x w i s ≤ idle d x w i t) ∧
  (∀ w t, 0 ≤ t → ∀ j, 0 ≤ amount d x w j t ∧
     d.renewalTime j w (d.completions j w (x.service j w t)) ≤ x.service j w t ∧
     x.service j w t < d.renewalTime j w (d.completions j w (x.service j w t)+1))
theorem original (d : Input p) (x : Plan p) :
    (model p).feasible d x ↔ Base d x ∧ (∀ w t, 0 ≤ t → ∀ i, d.heavy i →
        (d.increasesAt (idle d x w i) t ↔ queue d x w i t = 0)) :=
  ⟨fun ⟨a,b,c,e,f⟩ => ⟨⟨a,b,c,e⟩,f⟩,fun ⟨⟨a,b,c,e⟩,f⟩ => ⟨a,b,c,e,f⟩⟩
-- Instantiate only rule (4c) as full idleness with no work and full use otherwise.
def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  { model p with feasible := fun d x => Base d x ∧
      ∀ w t, 0 ≤ t → ∀ i, d.heavy i → HasDerivWithinAt (idle d x w i) (flag d x w i t) (Ioi t) t }
def candGraph (p : Parameter) := submitted p
def increment (d : Input p) (x : Plan p) (w : p.Omega) (i : Resource p) (s t : ℝ) :=
  ∑ j, if d.needs i j then x.service j w t - x.service j w s else 0
theorem busyDiff (d : Input p) (x : Plan p) (w : p.Omega) (i : Resource p) (s t : ℝ) :
    increment d x w i s t = busy d x w i t - busy d x w i s := by
  unfold increment busy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : d.needs i j <;> simp [hj]
theorem lipschitz (ok : (model p).accepts d) (hb : Base d x)
    (w : p.Omega) (j : Job p) (s t : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) :
    x.service j w t - x.service j w s ≤ t-s := by
  obtain ⟨i,hi⟩ := (ok.2.1 j).2.1
  have hmono := (hb.2.2.1 w i).2.2 s t ⟨hs,ht⟩
  unfold idle at hmono
  have le : x.service j w t - x.service j w s ≤ increment d x w i s t := by
    let f := fun k => if d.needs i k then x.service k w t - x.service k w s else 0
    have hk : ∀ k ∈ Finset.univ, 0 ≤ f k := fun k _ =>
      ite_nonneg (sub_nonneg.mpr ((hb.2.1 w k).2.2 s t ⟨hs,ht⟩)) le_rfl
    simpa only [f,if_pos hi] using Finset.single_le_sum hk (Finset.mem_univ j)
  rw [busyDiff] at le
  linarith
theorem idleLipschitz (hb : Base d x) (w : p.Omega) (i : Resource p)
    (s t : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) :
    0 ≤ idle d x w i t - idle d x w i s ∧ idle d x w i t - idle d x w i s ≤ t-s := by
  refine ⟨sub_nonneg.mpr ((hb.2.2.1 w i).2.2 _ _ ⟨hs,ht⟩),?_⟩
  have hi : 0 ≤ increment d x w i s t :=
    Finset.sum_nonneg (fun j _ => ite_nonneg (sub_nonneg.mpr ((hb.2.1 w j).2.2 s t ⟨hs,ht⟩)) le_rfl)
  rw [busyDiff] at hi
  unfold idle
  linarith
theorem idleCont (h : Law d) (hs : Service d x) (w : p.Omega) (i : Resource p) :
    d.continuousPath (idle d x w i) := by
  apply (h.path _).mpr
  unfold idle busy
  refine continuousOn_id.sub (continuousOn_finset_sum _ (fun j _ => ?_))
  by_cases hj : d.needs i j
  · simp only [if_pos hj]
    exact (h.path _).mp (hs w j).2.1
  · simp only [if_neg hj]
    exact continuousOn_const
theorem growth (h : Law d) (hb : Base d x) (w : p.Omega) (i : Resource p) :
    (∀ t, 0 ≤ t → HasDerivWithinAt (idle d x w i) (flag d x w i t) (Ioi t) t) ↔
    (∀ t, 0 ≤ t → idle d x w i t =
      d.integral (fun u => if 0 ≤ u ∧ u ≤ t then (if queue d x w i u = 0 then 1 else 0) else 0)) := by
  have hs := hb.2.1
  rw [calculus _ _ (flagMeas h hs w i) (fun t => by unfold flag; split <;> simp)
    (stationary h hs w i) ((h.path _).mp (hb.2.2.1 w i).2.1) (hb.2.2.1 w i).1]
  exact forall_congr' (fun t => forall_congr' (fun ht => by rw [integrate h x w i t ht]))
theorem constraints (ok : (model p).accepts d) (h : Law d) (x : Plan p) :
    (refGraph p).feasible d x ↔ (candGraph p).feasible d x := by
  constructor
  · rintro ⟨hb,hr⟩
    refine ⟨fun j w => (hb.2.1 w j).1,fun j w => (hb.2.1 w j).2,?_,hb.1,?_,
      fun j w t ht => (hb.2.2.2 w t ht j).1,fun j w t ht => (hb.2.2.2 w t ht j).2,
      fun i hi w => (growth h hb w i).mp (fun t ht => hr w t ht i hi)⟩
    · intro j w t ht
      refine ⟨lower hb.2.1 w j t ht,?_⟩
      simpa only [(hb.2.1 w j).1,sub_zero] using lipschitz ok hb w j 0 t le_rfl ht
    · rintro i w s t ⟨hs,hst⟩
      change increment d x w i s t ≤ t-s
      rw [busyDiff]
      have hh := (hb.2.2.1 w i).2.2 _ _ ⟨hs,hst.le⟩
      unfold idle at hh
      linarith
  · rintro ⟨hz,hc,_hl,hm,hcap,hq,htime,hint⟩
    have hs : Service d x := fun w j => ⟨hz j w,hc j w⟩
    have hb : Base d x := by
      refine ⟨hm,hs,fun w i => ⟨?_,idleCont h hs w i,?_⟩,
        fun w t ht j => ⟨hq j w t ht,htime j w t ht⟩⟩
      · simp [idle,busy,hz]
      · rintro s t ⟨hs',ht⟩
        rcases ht.eq_or_lt with rfl|hlt
        · exact le_rfl
        have cap : increment d x w i s t ≤ t-s := hcap i w s t ⟨hs',hlt⟩
        rw [busyDiff] at cap
        unfold idle
        linarith
    exact ⟨hb,fun w t ht i hi => (growth h hb w i).mpr (hint i hi w) t ht⟩
theorem objective (h : Law d) (x : Plan p) :
    (refGraph p).value d x = (candGraph p).value d x := by
  dsimp only [refGraph,candGraph,model,submitted]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  apply congrArg (d.holding j * ·)
  apply congrArg d.expect
  funext w
  rw [h.integrate,h.integrate]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  simp only [if_pos (show 0 ≤ t from ht),zero_sub,neg_mul,pow_two,mul_assoc,mul_div_assoc]
theorem full (d : Input p) (ok : (model p).accepts d) (h : Law d) (y : Plan p) (v : Value p) :
    Reachable (refGraph p) d y v ↔ Reachable (candGraph p) d y v := by
  constructor
  · rintro ⟨x,hx,hy,hv⟩
    exact ⟨x,(constraints ok h x).mp hx,hy,(objective h x).symm.trans hv⟩
  · rintro ⟨x,hx,hy,hv⟩
    exact ⟨x,(constraints ok h x).mpr hx,hy,(objective h x).trans hv⟩
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ⟨1,1,Unit⟩
  let data : Input q := ⟨1,1,fun _ => 1,fun _ _ => True,fun _ => True,fun _ _ => 0,
    fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ k => (k:ℝ),fun _ => True,fun _ => True,
    fun _ _ => True,fun _ => 0,fun _ => 0⟩
  let x : Plan q := ⟨fun _ _ _ => 0⟩
  refine PlanGraph.refOnly (a := model q) (b := submitted q) data x ?_ ?_ ?_ (h q)
  · norm_num [model,data,q]
    exact fun _ _ => @Subsingleton.elim (Fin 1) _ _ _
  · rw [original]
    norm_num [Base,Service,idle,busy,amount,queue,data,q,x]
  · rintro ⟨z,hz,hp,_⟩
    change z = x at hp
    subst z
    have bad := hz.2.2.2.2.2.2.2 0 trivial () 1 zero_le_one
    norm_num [data,q,x] at bad
end
end IdleRate
#print axioms IdleRate.lower
#print axioms IdleRate.flagMeas
#print axioms IdleRate.stationary
#print axioms IdleRate.calculus
#print axioms IdleRate.integrate
#print axioms IdleRate.original
#print axioms IdleRate.busyDiff
#print axioms IdleRate.lipschitz
#print axioms IdleRate.idleLipschitz
#print axioms IdleRate.idleCont
#print axioms IdleRate.growth
#print axioms IdleRate.constraints
#print axioms IdleRate.objective
#print axioms IdleRate.full
#print axioms IdleRate.separation
