import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.GiryMonad
namespace ShipRefuel
open MeasureTheory Set Filter
noncomputable section

-- Route (1,2), initial state (p,r)=(1,0), capacity 1, consumption 1, terminal price 0.
-- The first quoted price range is [0,1] and its supplied mean is 0.
-- f_bounds is restricted to its declared leg indices for qcMin and qcMax.
def policy (p r : ℝ) := 1 - r
def actions (r x : ℝ) : Prop := max 0 (1-r) ≤ x ∧ x ≤ 1-r
theorem forcedAction {r x : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : actions r x ↔ x = policy 0 r := by
  unfold actions policy
  rw [max_eq_right (sub_nonneg.mpr hr.2)]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩
-- Singleton transition law at (p',c)=(0,1). Thus balance and cost hold a.s.
def transition : Measure (ℝ × ℝ) := Measure.dirac (0,1)
def fuel (r x : ℝ) (z : ℝ × ℝ) := r+x-z.2
def terminalCost (_ _ : ℝ) := (0 : ℝ)
def bill (p r x : ℝ) := p*x+∫ z, terminalCost z.1 (fuel r x z) ∂transition
theorem simpleBill (p r x : ℝ) : bill p r x = p*x := by simp [bill, terminalCost]
theorem sails {p r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : actions r (policy p r) ∧
    (∀ᵐ z ∂transition, z.1 = 0 ∧ z.2 = 1 ∧ fuel r (policy p r) z = 0) := by
  refine ⟨(forcedAction hr).2 rfl,?_⟩
  simp [transition, fuel, policy]
theorem bellman {p r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    actions r (policy p r) ∧ ∀ x, actions r x → bill p r x = p * policy p r := by
  refine ⟨(sails (p:=p) hr).1,?_⟩
  intro x hx
  rw [(forcedAction hr).1 hx,simpleBill]
  rfl

-- Native support at the observed price: every open neighborhood has positive mass.
def compatibleAtOne (μ : Measure ℝ) := ∀ ε:ℝ, 0<ε → 0<μ (Ioo (1-ε) (1+ε))
-- Bounded supported real prices have a well-defined integral equal to their published mean.
theorem noCompatibleLaw : ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    (∀ᵐ p ∂μ, p ∈ Icc (0:ℝ) 1) ∧ Integrable (fun p:ℝ => p) μ ∧
    (∫ p:ℝ, p ∂μ) = 0 ∧ compatibleAtOne μ := by
  rintro ⟨μ,_, h01, hint, hmean, hobs⟩
  have hpos : 0 ≤ᵐ[μ] (fun p:ℝ => p) := h01.mono (fun _ h => h.1)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hpos hint).1 hmean
  have hnull : μ (Ioo (1-(1/2:ℝ)) (1+(1/2:ℝ))) = 0 := by
    apply MeasureTheory.measure_mono_null (t := {p:ℝ | ¬p = 0})
    · intro p hp h0
      have hlt := hp.1
      change p = 0 at h0
      linarith
    · change μ {p:ℝ | ¬p=0} = 0
      exact (ae_iff.mp hz)
  have h := hobs (1/2) (by norm_num)
  rw [hnull] at h
  exact lt_irrefl _ h

-- The one-stage trajectory bill and its minimum coincide since the action is unique.
theorem harnessCounterexample :
    (0:ℝ)∈Icc (0:ℝ) 1 ∧ (1:ℝ)∈Icc (0:ℝ) 1 ∧
    (∀ p r:ℝ, r∈Icc (0:ℝ) 1 → actions r (policy p r) ∧
        (∀ᵐ z ∂transition, z.1=0 ∧ z.2=1 ∧ fuel r (policy p r) z=0)) ∧
    (∀ p r:ℝ, r∈Icc (0:ℝ) 1 → ∀ x, actions r x → bill p r x=p * policy p r) ∧
    bill 1 0 (policy 1 0)=1 ∧
    ¬∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
        (∀ᵐ p ∂μ, p∈Icc (0:ℝ) 1) ∧ Integrable (fun p:ℝ => p) μ ∧
        (∫ p:ℝ, p ∂μ)=0 ∧ compatibleAtOne μ := by
  refine ⟨by simp,by simp,fun _ _ hr => sails hr,fun _ _ hr => (bellman hr).2,?_,noCompatibleLaw⟩
  norm_num [simpleBill,policy]
#print axioms harnessCounterexample
end
end ShipRefuel
namespace PortBellman
open MeasureTheory Set Filter
noncomputable section
abbrev State := ℝ × ℝ
abbrev Shock := ℝ × ℝ
structure Route where
  V : ℝ
  qmax : ℕ → ℝ
  dom : ℕ → Set State
  outcomes : ℕ → Set Shock
  K : ℕ → State → Measure Shock
def actions (d : Route) (i : ℕ) (s : State) :=
  Icc (max 0 (d.qmax i-s.2)) (d.V-s.2)
def after (s : State) (x : ℝ) (z : Shock) : State := (z.1,s.2+x-z.2)
def accepted (d : Route) (i : ℕ) (s : State) (x : ℝ) : Set Shock :=
  {z | z ∈ d.outcomes i ∧ after s x z ∈ d.dom (i+1)}
-- Native data condition from the statement, checked for every allowed purchase.
def stays (d : Route) := ∀ i s, s ∈ d.dom i → ∀ x, x ∈ actions d i s →
  ∀ᵐ z ∂(d.K i s), z ∈ accepted d i s x
def expected (d : Route) (i : ℕ) (s : State) (x : ℝ) (u : State → ℝ) :=
  x*s.1 + ∫ z, u (after s x z) ∂d.K i s
def restricted (d : Route) (i : ℕ) (s : State) (x : ℝ) (u : State → ℝ) :=
  s.1*x + ∫ z in accepted d i s x, u (after s x z) ∂d.K i s
theorem step (d : Route) (stable : stays d) (i : ℕ) {s : State} (hs : s ∈ d.dom i)
    {x : ℝ} (hx : x ∈ actions d i s) {u v : State → ℝ} (h : EqOn u v (d.dom (i+1))) :
    expected d i s x u = restricted d i s x v := by
  unfold expected restricted
  rw [Measure.restrict_eq_self_of_ae_mem (stable i s hs x hx),mul_comm x]
  congr 1
  apply integral_congr_ae
  exact (stable i s hs x hx).mono (fun z hz => h hz.2)
abbrev Policy := ℕ → State → ℝ
def feasible (d : Route) (π : Policy) := ∀ i s, s ∈ d.dom i → π i s ∈ actions d i s
def referenceBill (d : Route) (π : Policy) : ℕ → ℕ → State → ℝ
  | 0,_,_ => 0
  | n+1,i,s => expected d i s (π i s) (referenceBill d π n (i+1))
def candidateBill (d : Route) (π : Policy) : ℕ → ℕ → State → ℝ
  | 0,_,_ => 0
  | n+1,i,s => restricted d i s (π i s) (candidateBill d π n (i+1))
theorem fixedPolicy (d : Route) (hd : stays d) (π : Policy) (hp : feasible d π) (legs : ℕ) :
    ∀ i, EqOn (referenceBill d π legs i) (candidateBill d π legs i) (d.dom i) := by
  induction legs with
  | zero => intro i s _; rfl
  | succ n ih =>
    intro i s hs
    exact step d hd i hs (hp i s hs) (ih (i+1))
def referenceValues (d : Route) : ℕ → ℕ → State → ℝ
  | 0,_,_ => 0
  | n+1,i,s => sInf ((fun x => expected d i s x (referenceValues d n (i+1))) '' actions d i s)
def candidateValues (d : Route) : ℕ → ℕ → State → ℝ
  | 0,_,_ => 0
  | n+1,i,s => sInf ((fun x => restricted d i s x (candidateValues d n (i+1))) '' actions d i s)
theorem bellmanEquality (d : Route) (hd : stays d) (legs : ℕ) :
    ∀ i, EqOn (referenceValues d legs i) (candidateValues d legs i) (d.dom i) := by
  induction legs with
  | zero => intro i s _; rfl
  | succ n ih =>
    intro i s hs
    change sInf _ = sInf _
    congr 1
    apply Set.image_congr
    intro x hx
    exact step d hd i hs hx (ih (i+1))
theorem allMinimizers (d : Route) (hd : stays d) (legs i : ℕ) {s : State} (hs : s ∈ d.dom i) :
    {x ∈ actions d i s | ∀ y ∈ actions d i s, expected d i s x (referenceValues d legs (i+1)) ≤
       expected d i s y (referenceValues d legs (i+1))} =
    {x ∈ actions d i s | ∀ y ∈ actions d i s, restricted d i s x (candidateValues d legs (i+1)) ≤
       restricted d i s y (candidateValues d legs (i+1))} := by
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  constructor
  · rintro ⟨hx,hm⟩
    refine ⟨hx,fun y hy => ?_⟩
    rw [← step d hd i hs hx (bellmanEquality d hd legs (i+1)),← step d hd i hs hy (bellmanEquality d hd legs (i+1))]
    exact hm y hy
  · rintro ⟨hx,hm⟩
    refine ⟨hx,fun y hy => ?_⟩
    rw [step d hd i hs hx (bellmanEquality d hd legs (i+1)),step d hd i hs hy (bellmanEquality d hd legs (i+1))]
    exact hm y hy
#print axioms fixedPolicy
#print axioms bellmanEquality
#print axioms allMinimizers
end
end PortBellman
namespace PortEncoding
open MeasureTheory Set Filter
noncomputable section
attribute [local instance] Classical.propDecidable
abbrev S := ℝ × ℝ
def action (V upper r x : ℝ) := max 0 (upper-r) ≤ x ∧ x ≤ V-r
theorem fill_allowed {V a r x : ℝ} (h : action V a r x) : action V a r (V-r) := ⟨h.1.trans h.2,le_rfl⟩
-- Even when a printed input lower bound is negative, public fuel invariance for every purchase
-- implies actual consumption is nonnegative a.s. Test the always-allowed full tank purchase.
theorem normalize (V low high r x : ℝ) (μ : Measure S) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ z ∂μ, low ≤ z.2 ∧ z.2 ≤ high)
    (phys : ∀ y, action V high r y → ∀ᵐ z ∂μ, r + y-z.2 ∈ Icc (0:ℝ) V)
    (h : action V high r x) :
    0 ≤ high ∧ high ≤ V ∧ (∀ᵐ z ∂μ, max 0 low ≤ z.2 ∧ z.2 ≤ high) := by
  have hf := phys (V-r) (fill_allowed h)
  have hx : ∀ᵐ z ∂μ, max 0 low ≤ z.2 ∧ z.2 ≤ high := by
    filter_upwards [hs,hf] with z hs1 hs2
    exact ⟨max_le (by linarith [hs2.2]) hs1.1,hs1.2⟩
  obtain ⟨z,hz⟩ := hx.exists
  exact ⟨(le_max_left (0:ℝ) low).trans (hz.1.trans hz.2),by linarith [le_max_right (0:ℝ) (high-r),h.1,h.2],hx⟩
-- Off the valid conditional-kernel domain a total model may use a fallback kernel,
-- but it has no effect on any reachable starting state when the native domain is invariant.
def fillPolicy (V : ℝ) (D : Set S) (π : S → ℝ) : S → ℝ :=
  fun s => if s∈D then π s else V-s.2
theorem restrictExtend (V upper : ℝ) (D : Set S) (π : S → ℝ)
    (legal : ∀ s∈D, action V upper s.2 (π s)) (hu : upper ≤ V) :
    EqOn (fillPolicy V D π) π D ∧
      ∀ s : S, s.2 ∈ Icc (0:ℝ) V → action V upper s.2 (fillPolicy V D π s) := by
  refine ⟨fun s hs => by simp [fillPolicy,hs],?_⟩
  intro s hs
  by_cases hg : s∈D
  · simpa [fillPolicy,hg] using legal s hg
  · simp only [fillPolicy,hg,if_false]
    exact ⟨max_le (sub_nonneg.mpr hs.2) (by linarith),le_rfl⟩
#print axioms normalize
#print axioms restrictExtend
end
end PortEncoding
namespace ShipAttainment
open MeasureTheory Set
noncomputable section
attribute [local instance] Classical.propDecidable
-- Four calls, V=1, leg consumptions deterministically 0,1,1.
-- Stage 2 has price 0; stage 3 price 1 iff stage-2 arrival fuel is zero.
-- Stage 1 price is 0 or 1, each of positive probability; 0 is observed.
def price (r : ℝ) : ℝ := if r=0 then 1 else 0
theorem measurablePrice : Measurable price := measurable_const.ite (measurableSet_singleton 0) measurable_const
def action (m r x : ℝ) := x ∈ Icc (max 0 (m-r)) (1-r)
theorem laterAction {r x : ℝ} (h : r ∈ Icc (0:ℝ) 1) : action 1 r x ↔ x=1-r := by
  simp only [action,mem_Icc,max_eq_right (sub_nonneg.mpr h.2)]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩
theorem firstAction {r x : ℝ} (h : r ∈ Icc (0:ℝ) 1) : action 0 r x ↔ x∈Icc 0 (1-r) := by
  simp [action,max_eq_left (neg_nonpos.mpr h.1)]
-- Dirac integration over the joint pair (next price,leg consumption).
def step (p r x pn q : ℝ) (v : ℝ → ℝ → ℝ) := p*x +
  ∫ z : ℝ × ℝ, v z.1 (r+x-z.2) ∂Measure.dirac (pn,q)
theorem stepEq (p r x pn q : ℝ) (v : ℝ → ℝ → ℝ) :
    step p r x pn q v = p*x + v pn (r+x-q) := by simp [step]
def u3 (p r : ℝ) := p*(1-r)
def u2 (r : ℝ) := price r
def first (p r x : ℝ) := p*x+price (r+x)
theorem leg3 {p r x : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hx : action 1 r x) :
    step p r x 0 1 (fun _ _ => 0)=u3 p r ∧ r+x-1=0 := by
  rw [(laterAction hr).1 hx,stepEq]; constructor <;> simp [u3]
theorem leg2 {r x : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hx : action 1 r x) :
    step 0 r x (price r) 1 u3=u2 r ∧ r+x-1=0 := by
  rw [(laterAction hr).1 hx,stepEq]; constructor <;> simp [u3,u2]
theorem leg1 {p r x : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hx : action 0 r x) :
    step p r x 0 0 (fun _ r' => u2 r')=first p r x ∧ r+x∈Icc (0:ℝ) 1 := by
  refine ⟨by simp [stepEq,u2,first],?_⟩
  have h := (firstAction hr).1 hx
  exact ⟨add_nonneg hr.1 h.1,by linarith [h.2]⟩
def costs (p r : ℝ) : Set ℝ := first p r '' {x | action 0 r x}
theorem lower {p r x : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) (hx : action 0 r x) :
    0 ≤ first p r x := by
  have h := (firstAction hr).1 hx
  have q : 0 ≤ price (r+x) := by unfold price; split <;> norm_num
  exact add_nonneg (mul_nonneg hp.1 h.1) q
-- For every admissible initial state the declared infimum is 0.
theorem infValue {p r : ℝ} (hp : p∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) :
    IsGLB (costs p r) 0 := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact lower hp hr hx
  · intro b hb
    by_cases h0 : r=0
    · subst r
      by_contra h
      have bp : 0<b := lt_of_not_ge h
      let x := min (b/2) 1
      have xp : 0 < x := lt_min (by linarith) (by norm_num)
      have bx : x<b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have xm : x≤1 := min_le_right _ _
      have ax : action 0 0 x := (firstAction (by norm_num : (0:ℝ)∈Icc (0:ℝ) 1)).2 ⟨xp.le, by simpa using xm⟩
      have hbx := hb (show first p 0 x ∈ costs p 0 from ⟨x,ax,rfl⟩)
      have px := mul_le_mul_of_nonneg_right hp.2 xp.le
      simp [first,price,xp.ne'] at hbx
      linarith
    · have ax : action 0 r 0 := (firstAction hr).2 ⟨le_rfl,sub_nonneg.mpr hr.2⟩
      have hv := hb (show first p r 0 ∈ costs p r from ⟨0,ax,rfl⟩)
      simpa [first,price,h0] using hv
theorem observedOptimum : IsLeast (costs 0 0) 0 := by
  refine ⟨⟨1,(firstAction (by norm_num : (0:ℝ)∈Icc (0:ℝ) 1)).2 (by norm_num),by norm_num [first,price]⟩,?_⟩
  exact (infValue (by norm_num) (by norm_num)).1
theorem noMinimum : ¬∃ z, IsLeast (costs 1 0) z := by
  rintro ⟨z,h⟩
  have hz : z=0 := h.isGLB.unique (infValue (by norm_num) (by norm_num))
  obtain ⟨x,hx,hz'⟩ := h.1
  have h₀ : 0≤x := ((firstAction (by norm_num : (0:ℝ)∈Icc (0:ℝ) 1)).1 hx).1
  by_cases he : x=0
  · simp [first,price,he,hz] at hz'
  · simp [first,price,he,hz] at hz'
open scoped ENNReal
-- The common published first and third price marginal is uniform on the two atoms.
def firstLaw : Measure ℝ :=
  (2:ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2:ℝ≥0∞)⁻¹ • Measure.dirac 1
theorem firstProb : IsProbabilityMeasure firstLaw := by
  constructor
  norm_num [firstLaw,Measure.add_apply,Measure.smul_apply,ENNReal.inv_two_add_inv_two]
theorem observedBoth : 0<firstLaw {0} ∧ 0<firstLaw {1} := by
  norm_num [firstLaw,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
def exoOrder (p : ℝ) := if p=0 then (1:ℝ) else 0
theorem exoConsistency : (firstLaw.map (fun p => price (exoOrder p))) = firstLaw := by
  have hx : Measurable (fun p => price (exoOrder p)) :=
    measurablePrice.comp (measurable_const.ite (measurableSet_singleton 0) measurable_const)
  rw [firstLaw,Measure.map_add _ _ hx,Measure.map_smul,Measure.map_smul,
      Measure.map_dirac hx,Measure.map_dirac hx]
  norm_num [exoOrder,price]
-- Codex's/GPT-direct's all-state infimum plus the observed-start minimum can coexist.
-- The reference all-state minimum assertion cannot hold for the same instances.
theorem infVsMin :
   IsProbabilityMeasure firstLaw ∧ (0<firstLaw {0} ∧ 0<firstLaw {1}) ∧
   firstLaw.map (fun p => price (exoOrder p)) = firstLaw ∧ Measurable price ∧
   (∀ p r x, r∈Icc (0:ℝ) 1 → action 1 r x → step p r x 0 1 (fun _ _ => 0)=u3 p r ∧ r+x-1=0) ∧
   (∀ r x, r∈Icc (0:ℝ) 1 → action 1 r x → step 0 r x (price r) 1 u3=u2 r ∧ r+x-1=0) ∧
   (∀ p r x, r∈Icc (0:ℝ) 1 → action 0 r x → step p r x 0 0 (fun _ r' => u2 r')=first p r x ∧ r+x∈Icc (0:ℝ) 1) ∧
   (∀ p r:ℝ, p∈Icc (0:ℝ) 1 → r∈Icc (0:ℝ) 1 → IsGLB (costs p r) 0) ∧
   IsLeast (costs 0 0) 0 ∧ ¬∃ z, IsLeast (costs 1 0) z := by
  exact ⟨firstProb,observedBoth,exoConsistency,measurablePrice,fun _ _ _ hr hx => leg3 hr hx,fun _ _ hr hx => leg2 hr hx,
    fun _ _ _ hr hx => leg1 hr hx,fun _ _ hp hr => infValue hp hr,observedOptimum,noMinimum⟩
#print axioms infVsMin
end
end ShipAttainment
namespace Voyage
open MeasureTheory Set Filter
noncomputable section
attribute [local instance] Classical.propDecidable
abbrev State := ℝ × ℝ
abbrev Shock := ℝ × ℝ
abbrev Buy := ℕ → State → ℝ
abbrev Event := State × ℝ × Shock
structure PortData where
  capacity : ℝ
  qmax : ℕ → ℝ
  coordinate : ℕ → Set State
  active : ℕ → Set State
  shocks : ℕ → Set Shock
  kernel : ℕ → State → Measure Shock
  -- Source data: every active state is in its price/fuel box.
  activeBox : ∀ i, active i ⊆ coordinate i
  fuelBox : ∀ i s, s ∈ coordinate i → s.2 ∈ Icc 0 capacity
def after (s : State) (x : ℝ) (z : Shock) : State := (z.1,s.2+x-z.2)
def A (d : PortData) (i : ℕ) (s : State) := Icc (max 0 (d.qmax i-s.2)) (d.capacity-s.2)
def good (d : PortData) (B : ℕ → Set State) (i : ℕ) (s : State) (x : ℝ) :=
  {z | z ∈ d.shocks i ∧ after s x z ∈ B (i+1)}
def stable (d : PortData) (N : ℕ) := ∀ i<N, ∀ s∈d.active i, ∀ x∈A d i s,
    ∀ᵐ z ∂d.kernel i s, z ∈ good d d.active i s x
def legal (d : PortData) (B : ℕ → Set State) (N : ℕ) (π : Buy) :=
  ∀ i<N, ∀ s∈ B i, π i s ∈ A d i s
def extend (d : PortData) (π : Buy) : Buy :=
  fun i s => if s∈d.active i then π i s else d.capacity-s.2
theorem liftLegal (d : PortData) (N : ℕ) (π : Buy) (hf : legal d d.active N π)
    (hV : ∀ i<N, d.qmax i ≤ d.capacity) : legal d d.coordinate N (extend d π) := by
  intro i hi s hs
  by_cases h : s∈d.active i
  · simpa [extend,h] using hf i hi s h
  · simp only [extend,h,if_false,A,mem_Icc]
    exact ⟨max_le (sub_nonneg.mpr (d.fuelBox i s hs).2) (by linarith [hV i hi]),le_rfl⟩
theorem restricts (d : PortData) (N : ℕ) (π : Buy) (hf : legal d d.coordinate N π) :
    legal d d.active N π := fun i hi s hs => hf i hi s (d.activeBox i hs)
-- Native iterated conditional joint law, including the actual order chosen before the shock.
-- The terminal function can price arbitrary paths, not just fuel cost or the optimum.
def path (K : ℕ → State → Measure Shock) (π : Buy) (endCost : List Event → State → ℝ) :
    ℕ → ℕ → State → List Event → ℝ
  | 0,_,s,h => endCost h s
  | n+1,i,s,h => ∫ z, path K π endCost n (i+1) (after s (π i s) z) ((s,π i s,z)::h) ∂K i s
-- Domain restrictions allow the Gemini/Codex/GPT set-integral convention.
def localPath (d : PortData) (B : ℕ → Set State) (K : ℕ → State → Measure Shock) (π : Buy)
    (endCost : List Event → State → ℝ) : ℕ → ℕ → State → List Event → ℝ
  | 0,_,s,h => endCost h s
  | n+1,i,s,h => ∫ z in good d B i s (π i s),
      localPath d B K π endCost n (i+1) (after s (π i s) z) ((s,π i s,z)::h) ∂K i s
def bill (h : List Event) (_ : State) : ℝ := (h.map (fun e => e.1.1*e.2.1)).sum
theorem samePath (d : PortData) (N : ℕ) (hd : stable d N) (B : ℕ → Set State)
    (hB : ∀ i, d.active i ⊆ B i) (K' : ℕ → State → Measure Shock)
    (hK : ∀ i<N, EqOn (K' i) (d.kernel i) (d.active i))
    (π π' : Buy) (hp : legal d d.active N π) (hπ : ∀ i<N, EqOn (π' i) (π i) (d.active i))
    (F : List Event → State → ℝ) (n : ℕ) : ∀ i, i+n ≤ N → ∀ s∈d.active i, ∀ h,
      path d.kernel π F n i s h = localPath d B K' π' F n i s h := by
  induction n with
  | zero => intro i hi s hs h; rfl
  | succ n ih =>
    intro i hi s hs h
    have ilt : i<N := by omega
    have hbuy := hπ i ilt hs
    have hk := hK i ilt hs
    have hstable := hd i ilt s hs (π i s) (hp i ilt s hs)
    have hwide : ∀ᵐ z ∂d.kernel i s, z ∈ good d B i s (π i s) :=
      hstable.mono (fun z hz => ⟨hz.1,hB (i+1) hz.2⟩)
    rw [path,localPath,hbuy,hk,Measure.restrict_eq_self_of_ae_mem hwide]
    apply integral_congr_ae
    exact hstable.mono (fun z hz => ih (i+1) (by omega) _ hz.2 _)
-- Forming the deterministic fuel/price update with the Dirac factor in the submitted
-- product path law gives exactly the same integrand that is used in the native path.
theorem deterministicFactor (s : State) (x : ℝ) (z : Shock) (f : State → ℝ) :
    ∫ s', f s' ∂Measure.dirac (after s x z) = f (after s x z) := by simp
theorem fullPolicyGraph (d : PortData) (N : ℕ) (hd : stable d N)
    (hV : ∀ i<N, d.qmax i≤d.capacity) (s : State) (h0 : s∈d.active 0)
    (K' : ℕ → State → Measure Shock) (hK : ∀ i<N, EqOn (K' i) (d.kernel i) (d.active i))
    (F : List Event → State → ℝ) (π : Buy) (v : ℝ) :
  (legal d d.active N π ∧ path d.kernel π F N 0 s []=v) ↔
    ∃ π' : Buy, legal d d.coordinate N π' ∧
      (∀ i<N, EqOn (π' i) (π i) (d.active i)) ∧ localPath d d.coordinate K' π' F N 0 s []=v := by
  constructor
  · rintro ⟨hp,hval⟩
    have eqp : ∀ i<N, EqOn ((extend d π) i) (π i) (d.active i) :=
      fun i _ s hs => by simp [extend,hs]
    refine ⟨extend d π,liftLegal d N π hp hV,eqp,?_⟩
    rw [← samePath d N hd d.coordinate d.activeBox K' hK π (extend d π) hp eqp F N 0 (by omega) s h0 []]
    exact hval
  · rintro ⟨π',hp',he,hv⟩
    have hp : legal d d.active N π := by
      intro i hi t ht
      rw [← he i hi ht]
      exact hp' i hi t (d.activeBox i ht)
    refine ⟨hp,?_⟩
    rw [samePath d N hd d.coordinate d.activeBox K' hK π π' hp he F N 0 (by omega) s h0 []]
    exact hv

def defaultKernel (d : PortData) (nextPrice : ℕ → ℝ) (i : ℕ) (s : State) : Measure Shock :=
  if s∈d.active i then d.kernel i s else Measure.dirac (nextPrice i,d.qmax i)
theorem kernelCoincides (d : PortData) (nextPrice : ℕ → ℝ) (i : ℕ) :
    EqOn (defaultKernel d nextPrice i) (d.kernel i) (d.active i) := by
  intro s hs; simp [defaultKernel,hs]
theorem measurablePolicyLift (d : PortData) (π : Buy) (i : ℕ) (hd : MeasurableSet (d.active i))
    (hp : Measurable ((d.active i).restrict (π i))) : Measurable (extend d π i) := by
  apply measurable_of_restrict_of_restrict_compl hd
  · have h : (d.active i).restrict (extend d π i) = (d.active i).restrict (π i) := by
      funext s; simp [Set.restrict,extend,s.2]
    rwa [h]
  · have h : (d.active i)ᶜ.restrict (extend d π i) =
        (fun s : ↥((d.active i)ᶜ : Set State) => d.capacity-s.1.2) := by
      funext s
      have hn : s.val ∉ d.active i := s.property
      simp [Set.restrict,extend,hn]
    rw [h]
    exact measurable_const.sub (measurable_snd.comp measurable_subtype_coe)
theorem feasibleCapacity (d : PortData) (N : ℕ) (hd : stable d N) (π : Buy)
    (hp : legal d d.active N π) (init : (d.active 0).Nonempty)
    (pr : ∀ i s, IsProbabilityMeasure (d.kernel i s)) : ∀ i<N, d.qmax i ≤ d.capacity := by
  have populated : ∀ i, i≤N → (d.active i).Nonempty := by
    intro i
    induction i with
    | zero => intro _; exact init
    | succ i ih =>
      intro hi
      have prior : i<N := by omega
      obtain ⟨s,hs⟩ := ih prior.le
      letI := pr i s
      have he := hd i prior s hs (π i s) (hp i prior s hs)
      obtain ⟨z,hz⟩ := he.exists
      exact ⟨_,hz.2⟩
  intro i hi
  obtain ⟨s,hs⟩ := populated i hi.le
  have hx := hp i hi s hs
  have lo := le_max_right (0:ℝ) (d.qmax i-s.2)
  exact (sub_le_sub_iff_right _).1 (lo.trans (hx.1.trans hx.2))
-- Both directions include every economically feasible decision-labelled trajectory,
-- with the actual terminal payoff equal to the sum of pre-shock purchases times prices.
theorem entireObservedGraph (d : PortData) (N : ℕ) (hd : stable d N)
    (pr : ∀ i s, IsProbabilityMeasure (d.kernel i s)) (nextPrice : ℕ → ℝ)
    (start : State) (hs : start∈d.active 0) (π : Buy) (v : ℝ) :
  (legal d d.active N π ∧ path d.kernel π bill N 0 start []=v) ↔
    ∃ π' : Buy, legal d d.coordinate N π' ∧ (∀ i<N, EqOn (π' i) (π i) (d.active i)) ∧
      localPath d d.coordinate (defaultKernel d nextPrice) π' bill N 0 start []=v := by
  constructor
  · intro h
    exact (fullPolicyGraph d N hd (feasibleCapacity d N hd π h.1 ⟨_,hs⟩ pr) start hs _
      (fun i _ => kernelCoincides d nextPrice i) bill π v).1 h
  · rintro ⟨π',hπ',he,hv⟩
    have hπ : legal d d.active N π := by
      intro i hi s h
      rw [← he i hi h]
      exact hπ' i hi s (d.activeBox i h)
    refine (fullPolicyGraph d N hd (feasibleCapacity d N hd π hπ ⟨_,hs⟩ pr) start hs _
      (fun i _ => kernelCoincides d nextPrice i) bill π v).2 ⟨π',hπ',he,hv⟩

-- Off-domain deterministic shock: a legal next price and the declared maximum consumption.
theorem physicalDefault (V high r x p : ℝ) (hr : r∈Icc (0:ℝ) V) (hn : 0≤high)
    (hx : x∈Icc (max 0 (high-r)) (V-r)) :
    ∀ᵐ z : Shock ∂Measure.dirac (p,high), z.1=p ∧ z.2=high ∧
      r+x-z.2∈Icc (0:ℝ) V := by
  have hlo := (le_max_right (0:ℝ) (high-r)).trans hx.1
  have hup := hx.2
  simp
  constructor <;> linarith
-- Formal Borel/complete-measure policy representation at a fixed occupancy law.
-- Clipping its Borel version enforces the action interval on *all* physical states.
theorem borelRepresentative (V high : ℝ) (hu : high≤V) (μ : Measure State) (f : State→ℝ)
    (hm : AEMeasurable f μ) (hf : ∀ᵐ s ∂μ, f s ∈ Icc (max 0 (high-s.2)) (V-s.2)) :
    ∃ g : State → ℝ, Measurable g ∧ f=ᵐ[μ] g ∧
       ∀ s:State, s.2∈Icc (0:ℝ) V → g s ∈ Icc (max 0 (high-s.2)) (V-s.2) := by
  let g : State → ℝ := fun s => min (V-s.2) (max (max 0 (high-s.2)) (hm.mk f s))
  refine ⟨g, (measurable_const.sub measurable_snd).min
    ((measurable_const.max (measurable_const.sub measurable_snd)).max hm.measurable_mk),?_,?_⟩
  · filter_upwards [hm.ae_eq_mk,hf] with s h hz
    change _ = min _ (max _ _)
    rw [← h,max_eq_right hz.1,min_eq_right hz.2]
  · intro s hs
    exact ⟨le_min (max_le (sub_nonneg.mpr hs.2) (by linarith)) (le_max_left _ _),min_le_left _ _⟩
-- Given a current-path law, substituting an a.s. equal decision has exactly the same
-- next joint state/shock law, even for arbitrary state-dependent price and consumption.
theorem sameNextLaw (μ : Measure State) (K : State → Measure Shock) (π π' : State → ℝ)
    (he : π=ᵐ[μ] π') :
    μ.bind (fun s => (K s).map (fun z => (s,π s,z,after s (π s) z))) =
    μ.bind (fun s => (K s).map (fun z => (s,π' s,z,after s (π' s) z))) := by
  unfold Measure.bind
  congr 1
  apply Measure.map_congr
  exact he.mono (fun s h => by dsimp only; rw [h])
#print axioms borelRepresentative
#print axioms sameNextLaw
#print axioms physicalDefault

#print axioms measurablePolicyLift
#print axioms entireObservedGraph

#print axioms fullPolicyGraph
#print axioms deterministicFactor
end
end Voyage
