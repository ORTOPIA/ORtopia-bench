import Proof
-- status: counter
-- scope: 一件库存，按随机种子在时刻零取不同的到达强度，累计强度为零，参考可行但提交只允许确定性强度。反驳逐点图，不证明最优值不同。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
open Posting MeasureTheory Set Filter Classical
open scoped ENNReal
attribute [local instance] Classical.propDecidable
abbrev par : Parameter := ⟨1⟩
def price (l : ℝ) := (Real.sqrt l - l) / l
def D (q : ℝ) := (1/(1+q))^2
def dX : Input par := ⟨1,D,none,price⟩
theorem Dpos {q : ℝ} (h : 0 ≤ q) : 0 < D q :=
  pow_pos (one_div_pos.mpr (by linarith)) _
theorem Droot {q : ℝ} (h : 0 ≤ q) : Real.sqrt (D q) = 1/(1+q) :=
  Real.sqrt_sq (one_div_nonneg.mpr (by linarith))
theorem invD {q : ℝ} (h : 0 ≤ q) : price (D q) = q := by
  unfold price
  rw [div_eq_iff (Dpos h).ne',Droot h]
  unfold D
  have hx : 1+q ≠ 0 := by linarith
  field_simp
  ring
theorem rateRange : refrates dX = Icc (0:ℝ) 1 := by
  ext l
  change l∈insert 0 (D '' Ici 0) ↔ _
  constructor
  · rintro (rfl|⟨q,h,rfl⟩)
    · exact ⟨le_rfl,zero_le_one⟩
    · refine ⟨(Dpos h).le,?_⟩
      have hq : 0 ≤ q := h
      have v : 1/(1+q) ≤ 1 := (div_le_iff (by linarith : 0<1+q)).mpr (by linarith)
      exact pow_le_one _ (one_div_nonneg.mpr (by linarith)) v
  · rintro ⟨hl,hr⟩
    rcases hl.eq_or_lt with h|h
    · exact Or.inl h.symm
    · have hp := Real.sqrt_pos.2 h
      have hs := Real.sq_sqrt hl
      refine Or.inr ⟨1/Real.sqrt l-1,?_,?_⟩
      · change 0 ≤ 1/Real.sqrt l-1
        rw [sub_nonneg,le_div_iff hp]
        nlinarith
      · unfold D
        rw [show 1+(1/Real.sqrt l-1)=1/Real.sqrt l by ring,one_div_one_div,hs]
theorem revEq : refrevenue dX = (fun l : ℝ => Real.sqrt l-l) := by
  funext l
  change (if l=0 then 0 else l*price l) = _
  by_cases h : l=0
  · simp [h]
  · rw [if_neg h]; unfold price;field_simp
theorem concave (l m a : ℝ) (hl : 0≤l) (hm : 0≤m) (ha : 0≤a) (hb : a≤1) :
  a*(Real.sqrt l-l)+(1-a)*(Real.sqrt m-m) ≤ Real.sqrt (a*l+(1-a)*m)-(a*l+(1-a)*m) := by
  have hc : 0≤1-a := by linarith
  have hx := add_nonneg (mul_nonneg ha hl) (mul_nonneg hc hm)
  have e : (a*Real.sqrt l+(1-a)*Real.sqrt m)^2 + a*(1-a)*(Real.sqrt l-Real.sqrt m)^2 =
     a*l+(1-a)*m := by
    calc
      _ = a*Real.sqrt l^2+(1-a)*Real.sqrt m^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hl,Real.sq_sqrt hm]
  have le := mul_nonneg (mul_nonneg ha hc) (sq_nonneg (Real.sqrt l-Real.sqrt m))
  nlinarith [Real.sq_sqrt hx,Real.sqrt_nonneg (a*l+(1-a)*m)]
theorem topL (q : ℝ) (h : 0 ≤ q) : Real.sqrt q-q ≤ 1/4 := by
  nlinarith [sq_nonneg (Real.sqrt q-1/2),Real.sq_sqrt h]
theorem regularX : refregular dX := by
  have c : Continuous (refrevenue dX) := by
    rw [revEq]; exact Real.continuous_sqrt.sub continuous_id
  have t : Tendsto D atTop (nhds 0) := by
    have h : Tendsto (fun q : ℝ => 1+q) atTop atTop :=
      tendsto_atTop_mono' atTop (eventually_of_forall (fun q => by linarith : ∀ q : ℝ,q≤1+q)) tendsto_id
    unfold D
    simpa only [one_div,Function.comp_apply,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] using
      (tendsto_inv_atTop_zero.comp h).pow 2
  have v : refrevenue dX 0 = 0 := by simp [revEq]
  refine ⟨zero_lt_one,fun q h => (Dpos h).le,?_,?_,?_,fun q h _ => invD h,?_,c.continuousOn,?_,?_,?_,?_⟩
  · intro q h s g e
    change D s ≤ D q
    have hq : 0 ≤ q := h
    exact pow_le_pow_left (one_div_nonneg.mpr (by linarith)) (one_div_le_one_div_of_le (by linarith) (by linarith)) _
  · intro q h s g e
    exact (invD h).symm.trans ((congrArg price e).trans (invD g))
  · intro q h
    exact ⟨fun e => False.elim ((Dpos h).ne' e),fun e => nomatch e⟩
  · refine And.intro t ?_
    have b := (c.tendsto _).comp t
    rw [v] at b
    apply b.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with q h
    change (if D q = 0 then 0 else D q*price (D q))=q*D q
    rw [if_neg (Dpos h).ne',invD h,mul_comm]
  · rw [rateRange,revEq]
    refine ⟨1/4,?_⟩
    rintro _ ⟨q,h,rfl⟩
    exact topL q h.1
  · rw [rateRange,revEq]
    rintro l ⟨hl,gl⟩ m ⟨hm,gm⟩ a ha hb
    refine ⟨⟨?_,?_⟩,concave _ _ _ hl hm ha hb⟩
    · exact add_nonneg (mul_nonneg ha hl) (mul_nonneg (by linarith) hm)
    · nlinarith
  · simpa only [v] using (c.continuousWithinAt (x:=0) (s:=refrates dX) |>.tendsto)
  · rw [rateRange,revEq]
    have b : Real.sqrt (1/4)=1/2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤1/4),Real.sqrt_nonneg (1/4)]
    refine ⟨1/4,⟨by norm_num,by norm_num⟩,?_,?_⟩
    · intro q h;dsimp only;rw [b];linarith [topL q h.1]
    · intro q h e
      dsimp only at e
      rw [b] at e
      have eq : (Real.sqrt q-1/2)^2=0 := by nlinarith [Real.sq_sqrt h.1]
      have z := sq_eq_zero_iff.mp eq
      nlinarith [Real.sq_sqrt h.1]

local instance {α : Type} [MeasurableSpace α] : MeasurableSpace (Option α) :=
  MeasurableSpace.generateFrom
    ({E | ∃ A : Set α, MeasurableSet A ∧ E = Option.some '' A} ∪ {{none}})
open Lean in
macro "refhistory" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "history"
def rate : Plan par :=
  ⟨fun k _ seed t => if k=0 ∧ seed≤1/2 ∧ t=0 then 1 else 0⟩
def pathX (z : ℝ) : Path par := (z,fun _=>none)
def uni : Measure ℝ := volume.restrict (Icc 0 1)
def μ : Measure (Path par) := Measure.map pathX uni
def runX : Run par := ⟨rate,μ⟩
theorem mPath : Measurable pathX := measurable_id.prod_mk measurable_const
theorem allN : MeasurableSet ({w : Path par | ∀ i,w.2 i=none}) := by
  have h : MeasurableSet ({none} : Set (Option ℝ)) := MeasurableSpace.measurableSet_generateFrom
    (Or.inr (mem_singleton _))
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro i
  have b : Measurable (fun w : Path par => w.2 i) := (measurable_pi_apply i).comp measurable_snd
  exact b h
theorem supportX : ∀ᵐ w ∂μ,w.1∈Icc 0 1 ∧ ∀ i,w.2 i=none := by
  apply (ae_map_iff mPath.aemeasurable ((measurable_fst measurableSet_Icc).inter allN)).mpr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with z hz
  exact ⟨hz,fun _=>rfl⟩
theorem prob : IsProbabilityMeasure μ := by
  constructor
  rw [μ,Measure.map_apply mPath MeasurableSet.univ]
  simp [uni,Real.volume_Icc]
theorem cdf (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : (μ {w | w.1 ≤ z}).toReal = z := by
  change (μ (Prod.fst ⁻¹' Iic z)).toReal=z
  rw [μ,Measure.map_apply mPath (measurable_fst measurableSet_Iic)]
  change (uni (Iic z)).toReal=z
  rw [uni,Measure.restrict_apply measurableSet_Iic]
  have e : Iic z ∩ Icc (0:ℝ) 1 = Icc 0 z := by
    ext x
    exact ⟨fun h=>⟨h.2.1,h.1⟩,fun h=>⟨h.2,h.1,h.2.trans hz.2⟩⟩
  rw [e,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hz.1]
theorem goodX : refcontrols dX rate := by
  intro k
  constructor
  · have e : MeasurableSet {z : (Fin k → ℝ) × ℝ × ℝ | k=0 ∧ z.2.1 ≤ 1/2 ∧ z.2.2=0} :=
      (MeasurableSet.const _).inter (((measurable_fst.comp measurable_snd) measurableSet_Iic).inter
        ((measurable_snd.comp measurable_snd) (measurableSet_singleton _)))
    exact Measurable.ite e measurable_const measurable_const
  · intro h _ _ seed _ t _
    rw [rateRange]
    change (if k=0 ∧ seed≤1/2 ∧ t=0 then (1:ℝ) else 0) ∈ Icc 0 1 ∧
      (1 ≤ k → (if k=0 ∧ seed≤1/2 ∧ t=0 then (1:ℝ) else 0) = 0)
    split_ifs with b
    · exact ⟨⟨zero_le_one,le_rfl⟩,by omega⟩
    · exact ⟨⟨le_rfl,zero_le_one⟩,fun _=>rfl⟩
theorem hazardZero (a z : ℝ) (h : Fin 0 → ℝ) (seed : ℝ) (ha : 0 ≤ a) :
  (∫ t in Ioc a z,rate.rate 0 h seed t ∂StieltjesFunction.id.measure) = 0 := by
  rw [← integral_zero (μ:=StieltjesFunction.id.measure.restrict (Ioc a z)) (G:=ℝ)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp [rate,(lt_of_le_of_lt ha ht.1).ne']
theorem yes : (gold par).feasible dX runX := by
  refine ⟨goodX,⟨prob,?_,cdf,?_⟩,?_⟩
  · filter_upwards [supportX] with w hw
    exact ⟨hw.1,by simp [hw.2],by simp [hw.2]⟩
  · intro i H hH z hz
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    dsimp only
    have main (A : Set (Path par)) (f : Path par → ℝ) (hf : ∀ w,f w=1) :
       (μ (A ∩ {w | ∀ t, w.2 0 = some t → z<t})).toReal = ∫ w in A, f w ∂μ := by
      have E : (A ∩ {w | ∀ t, w.2 0 = some t → z<t} : Set (Path par)) =ᵐ[μ] A := by
        filter_upwards [supportX] with w hw
        exact propext ⟨fun h=>h.1,fun h=>⟨h,by simp [hw.2]⟩⟩
      rw [measure_congr E,funext hf,setIntegral_const]
      simp
    apply main
    intro w
    change Real.exp (-(∫ t in Ioc 0 z,rate.rate 0 (refhistory w 0) w.1 t ∂StieltjesFunction.id.measure))=1
    have v := hazardZero 0 z (refhistory w 0) w.1 le_rfl
    rw [v,neg_zero,Real.exp_zero]
  · letI := prob
    apply (integrable_const (0:ℝ) (μ:=μ)).congr
    filter_upwards [supportX] with w hw
    change (0:ℝ)=∑ i : Fin par.inventory, match w.2 i with
      | none => 0
      | some t => let l := runX.policy.rate i.val (refhistory w i.val) w.1 t
                  if l = 0 then 0 else dX.inverse l
    simp [hw.2]
theorem R14 : ¬∀ p:GParam,PlanGraph.Equivalent (model p) (submitted p) := by
  intro e
  obtain ⟨⟨u,V⟩,hx,hp,hv⟩ := ((e par).2 dX regularX rate _).mp ⟨_,yes,rfl,rfl⟩
  change u=rate at hp
  subst u
  have h := ((premium regularX rate _).mp ⟨V,hx,hv⟩).1
  have a := (h.2 0 (fun _ => 0) 0 (rootValid regularX)).2.1 1
  norm_num [l,rate] at a
end
#print axioms R14
#check R14
