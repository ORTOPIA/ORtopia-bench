namespace Pricing40
open WholeReference MeasureTheory Set Posting
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {p : GParam} {d : Input p} {u : Plan p}
open Lean in
macro "lastTime40" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "lastTime"

def fixSeed (u : Plan p) (r : ℝ) : Plan p := ⟨fun k h _ => u.rate k h r⟩

-- All reference controls, including the exceptional seed-dependent ones,
-- give admissible history policies at every fixed seed.
theorem sectionLaw {x : Run p} (hx : (model p).feasible d x)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : admissible d (fixSeed x.policy r) := by
  have hc : refcontrols d x.policy := hx.1
  constructor
  · intro k _ z
    have hm : Measurable (fun e : Stage k => x.policy.rate k e.1 r e.2) :=
      (hc k).1.comp (measurable_fst.prod_mk (measurable_const.prod_mk measurable_snd))
    exact ⟨_,hm (measurableSet_Iic (a:=z)),fun _ _ _ => Iff.rfl⟩
  · intro k h t v
    have hlast : lastTime40 k (fun i => h i.val) ≤ t := by
      change (if hk : 0 < k then h (⟨k-1,Nat.sub_lt hk (by decide)⟩ : Fin k).val else (0:ℝ)) ≤ t
      split
      · next hpos => exact (v.2.2.1 ⟨k-1,Nat.sub_lt hpos (by decide)⟩).2
      · exact v.2.1.1
    have hh : StrictMono (fun i : Fin k => h i.val) := fun i j hij => v.2.2.2 i j hij
    have C := (hc k).2 _ hh (fun i => ⟨(v.2.2.1 i).1,(v.2.2.1 i).2.trans v.2.1.2⟩)
      r hr t ⟨hlast,v.2.1.2⟩
    exact ⟨C.1,fun _ => rfl,fun hk => C.2 hk.ge⟩

-- A controlled Poisson sale kernel may be supplied as any measure satisfying
-- its survival function. The remaining mass is the no-sale event (payoff 0).
abbrev Kernel := ℕ → H → ℝ → Measure ℝ
def law (d : Input p) (u : Plan p) (K : Kernel) : Prop :=
  ∀ k h a, valid d k h a → k ≠ p.inventory →
    (K k h a) (Ioc a d.horizon)ᶜ = 0 ∧
    ∀ b ∈ Icc a d.horizon, K k h a (Ioc a b) =
        ENNReal.ofReal (1 - Real.exp (-(∫ s in Ioc a b, l u k h s)))

lemma canonical (hd : (model p).accepts d) (hu : admissible d u) :
    law d u (sale d u) := by
  intro k h a ha _
  refine ⟨?_,fun _ hb => survival hd hu ha hb⟩
  rw [sale,flow,withDensity_apply _ measurableSet_Ioc.compl,
    Measure.restrict_restrict measurableSet_Ioc.compl,compl_inter_self,
    Measure.restrict_empty,lintegral_zero_measure]

theorem determined (hd : (model p).accepts d) (hu : admissible d u)
    {K : Kernel} (hK : law d u K) {k : ℕ} {h : H} {a : ℝ}
    (ha : valid d k h a) (hk : k ≠ p.inventory) :
    K k h a = sale d u k h a := by
  obtain ⟨hs,hF⟩ := hK k h a ha hk
  obtain ⟨hr,hG⟩ := canonical hd hu k h a ha hk
  have fin : IsFiniteMeasure (K k h a) := by
    constructor
    rw [← measure_inter_conull (s:=univ) hs,univ_inter,hF _ (right_mem_Icc.mpr ha.2.1.2)]
    exact ENNReal.ofReal_lt_top
  apply Measure.ext_of_Iic
  intro b
  rw [← measure_inter_conull (s:=Iic b) hs,← measure_inter_conull (s:=Iic b) hr,
    inter_comm (Iic b),Ioc_inter_Iic]
  by_cases hb : a ≤ d.horizon ⊓ b
  · have hz : d.horizon ⊓ b ∈ Icc a d.horizon := ⟨hb, inf_le_left⟩
    exact (hF _ hz).trans (hG _ hz).symm
  · rw [Ioc_eq_empty (fun h => hb h.le),measure_empty,measure_empty]

-- Evaluation by rolling the kernel forward over the remaining inventory.
def cash (d : Input p) (u : Plan p) (K : Kernel) : ℕ → Aux
  | 0 => fun _ _ _ => 0
  | n+1 => fun k h a =>
      ∫ s, charge d u k h s + cash d u K n (k+1) (push k h s) s ∂K k h a

theorem revenue (hd : (model p).accepts d) (hu : admissible d u)
    {K : Kernel} (hK : law d u K) (n k : ℕ) (h : H) (a : ℝ)
    (ha : valid d k h a) (hn : p.inventory - k = n) :
    cash d u K n k h a = expected d u k h a := by
  induction n generalizing k h a with
  | zero => rw [cash,expected,hn,after]
  | succ m ih =>
    have hk : k ≠ p.inventory := by omega
    rw [cash,projects hd hu ha,step hd hu ha hk,← determined hd hu hK ha hk]
    apply integral_congr_ae
    have hs : ∀ᵐ s ∂K k h a, s ∈ Ioc a d.horizon := (hK k h a ha hk).1
    filter_upwards [hs] with s hS
    exact congrArg (charge d u k h s + ·) (ih _ _ _ (next ha hk hS) (by omega))

theorem integrableStep (hd : (model p).accepts d) (hu : admissible d u)
    {K : Kernel} (hK : law d u K) {k : ℕ} {h : H} {a : ℝ}
    (ha : valid d k h a) (hk : k ≠ p.inventory) :
    Integrable (fun s => charge d u k h s +
      cash d u K (p.inventory-(k+1)) (k+1) (push k h s) s) (K k h a) := by
  have hi : Integrable (fun s => charge d u k h s +
      expected d u (k+1) (push k h s) s) (K k h a) := by
    rw [determined hd hu hK ha hk]
    exact Posting.finite hd hu ha hk
  apply hi.congr
  have hs : ∀ᵐ s ∂K k h a, s ∈ Ioc a d.horizon := (hK k h a ha hk).1
  filter_upwards [hs] with s hS
  exact congrArg (charge d u k h s + ·) (revenue hd hu hK _ _ _ _ (next ha hk hS) rfl).symm

def payoff (d : Input p) (u : Plan p) (K : Kernel) :=
  cash d u K p.inventory 0 (fun _ => 0) 0

theorem exactPolicy (hd : (model p).accepts d) (u : Plan p) (v : ℝ) :
    (∃ K, admissible d u ∧ law d u K ∧ payoff d u K = v) ↔
    (∃ V : Aux, (submitted p).feasible d (u,V) ∧ (submitted p).value d (u,V) = v) := by
  rw [premium hd]
  constructor
  · rintro ⟨K,hu,hK,rfl⟩
    exact ⟨hu,(revenue hd hu hK _ _ _ _ (rootValid hd) (Nat.sub_zero _)).symm⟩
  · rintro ⟨hu,rfl⟩
    exact ⟨_,hu,canonical hd hu,revenue hd hu (canonical hd hu) _ _ _ _ (rootValid hd) (Nat.sub_zero _)⟩

-- Any independent private random tape selects a deterministic history rule.
-- This allows all tape laws and all next-sale kernels, with no density choice
-- or finite-support assumption on the tape. Every submitted policy lifts as
-- a constant tape, with its policy and its actual expected revenue unchanged.
theorem complete (hd : (model p).accepts d)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (model p).sense = .max ∧ (submitted p).sense = .max ∧
    (∀ (U : Ω → Plan p) (K : Ω → Kernel),
      (∀ w, admissible d (U w) ∧ law d (U w) (K w)) →
      Integrable (fun w => payoff d (U w) (K w)) μ →
      ∃ x, (submitted p).feasible d x ∧
        (∫ w, payoff d (U w) (K w) ∂μ) ≤ (submitted p).value d x) ∧
    (∀ x, (submitted p).feasible d x →
      ∃ (u : Plan p) (K : Kernel), u = (submitted p).observe d x ∧
        admissible d u ∧ law d u K ∧ (∫ _w, payoff d u K ∂μ) = (submitted p).value d x) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro U K legal hi
    obtain ⟨w,hw⟩ := exists_integral_le hi
    obtain ⟨V,hv,hv'⟩ := (exactPolicy hd (U w) _).mp ⟨_,(legal w).1,(legal w).2,rfl⟩
    exact ⟨_,hv,hw.trans hv'.ge⟩
  · rintro ⟨u,V⟩ hf
    obtain ⟨K,hu,hK,hv⟩ := (exactPolicy hd u _).mpr ⟨V,hf,rfl⟩
    exact ⟨u,K,rfl,hu,hK,by simpa [integral_const] using hv⟩
end
end Pricing40
#print axioms Pricing40.sectionLaw
#print axioms Pricing40.determined
#print axioms Pricing40.revenue
#print axioms Pricing40.exactPolicy
#print axioms Pricing40.integrableStep
#print axioms Pricing40.complete
