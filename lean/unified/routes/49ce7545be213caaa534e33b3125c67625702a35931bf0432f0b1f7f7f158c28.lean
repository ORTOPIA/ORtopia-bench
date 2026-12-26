import Upgrade
import Mathlib.MeasureTheory.Integral.SetIntegral
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
open MeasureTheory Classical
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {p : GParam}
structure Laws (d : GInput p) : Prop where
  zero : ∀ l, d.flow l d.discount (fun _ => 0) = 0
  flow : ∀ l, d.flow l d.discount (fun i => (if d.up i then d.revenue else 0) -
        (if d.up i then d.costUp else d.costDown)) ≤ d.flow l d.discount (fun _ => d.revenue)
  transfer : ∀ l f, (∀ i, 0 ≤ f i) → (∀ i j, d.precedes i j → f i ≤ f j) →
    0 ≤ d.transfer l d.discount f
  term : ∀ l a b c e, a ≤ c → b ≤ e →
    d.terminal l d.discount a b ≤ d.terminal l d.discount c e
  splitCost : ∀ l a, d.flow l d.discount (fun _ => a) +
    d.terminal l d.discount (a/d.discount) (a/d.discount) = a/d.discount

theorem bound (d : GInput p) (ha : (gold p).accepts d) (h : Laws d)
    (x : GPlan p) (hn : ∀ i, 0 ≤ x.payment i)
    (hm : ∀ i j, d.precedes i j → x.payment i ≤ x.payment j) (l : p.Law) :
    d.flow l d.discount (fun i => (if d.up i then d.revenue else 0) -
        (if d.up i then d.costUp else d.costDown)) -
      d.transfer l d.discount x.payment +
      d.terminal l d.discount
        (d.revenue / d.discount * (d.discount + d.repairSlow) /
          (d.discount + d.breakFast + d.repairSlow))
        (d.revenue / d.discount * d.repairSlow /
          (d.discount + d.breakFast + d.repairSlow)) ≤ d.revenue / d.discount := by
  obtain ⟨⟨hr,hv,_,_⟩,hb,hf,hs,_⟩ := ha
  have den := add_pos (add_pos hr (hb.trans hf)) hs
  have pos := (div_pos hv hr).le
  apply le_trans _ (h.splitCost l d.revenue).le
  apply add_le_add
  · apply le_trans (sub_le_self _ (h.transfer _ _ hn hm))
    exact h.flow l
  · apply h.term
    · exact (div_le_iff den).mpr (mul_le_mul_of_nonneg_left (by linarith) pos)
    · exact (div_le_iff den).mpr (mul_le_mul_of_nonneg_left (by linarith) pos)

theorem value (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold,submitted,WholeReference.model,if_true,if_false,zero_add]

theorem feas (d : GInput p) (ha : (gold p).accepts d) (h : Laws d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [gold,submitted,WholeReference.model,ite_not,if_true,if_false,zero_add,h.zero,add_zero,and_assoc]
  constructor
  · rintro ⟨a,b,c,s,t,u,q,ic,ir⟩
    have hn := fun i => (q i).1
    have hm := fun i j => (q j).2.2.2 i
    exact ⟨s,a,b,c,t,u,fun i => ⟨(q i).2.1,(q i).2.2.1,hn i⟩,
      hm,ic,ir,fun _ _ _ => bound d ha h x hn hm _⟩
  · rintro ⟨s,a,b,c,t,u,q,hm,ic,ir,_⟩
    exact ⟨a,b,c,s,t,u,fun i => ⟨(q i).2.2,(q i).1,(q i).2.1,fun j => hm j i⟩,ic,ir⟩

-- The normalized occupation is only used when the discounted lifetime
-- has positive mass. The two terminal masses already include discounting.
structure Occupation (p : GParam) [MeasurableSpace p.History] where
  raw : GInput p
  live : p.Law → Measure p.History
  prob : ∀ l, IsProbabilityMeasure (live l)
  up : p.Law → ℝ
  down : p.Law → ℝ
  positive : ∀ l, 0 ≤ up l ∧ 0 ≤ down l ∧ up l + down l ≤ 1
  paid : p.Law → (p.History → ℝ) → ℝ≥0
  state : MeasurableSet {i | raw.up i}

variable [MeasurableSpace p.History]
def data (a : Occupation p) : GInput p :=
  {a.raw with
    flow := fun l r f => ((1-(a.up l + a.down l))/r) * ∫ i, f i ∂a.live l
    transfer := fun l _ f => (a.paid l f : ℝ)
    terminal := fun l _ v w => a.up l*v + a.down l*w}

theorem valid (a : Occupation p) (ha : (gold p).accepts (data a)) : Laws (data a) := by
  have hd : 0 < a.raw.discount := ha.1.1
  have hu : 0 ≤ a.raw.costUp := ha.1.2.2.1
  have hv : 0 ≤ a.raw.costDown := ha.1.2.2.2
  have hr : 0 < a.raw.revenue := ha.1.2.1
  constructor
  · intro l
    simp [data]
  · intro l
    letI := a.prob l
    let f : p.History → ℝ := fun i =>
      (if a.raw.up i then a.raw.revenue else 0) -
        (if a.raw.up i then a.raw.costUp else a.raw.costDown)
    have hf : Integrable f (a.live l) := by
      let m := {i | a.raw.up i}
      have he : f = fun i => m.indicator (fun _ =>
          a.raw.revenue - a.raw.costUp + a.raw.costDown) i - a.raw.costDown := by
        funext i
        by_cases hi : a.raw.up i <;> simp [f,m,hi]
      rw [he]
      exact ((integrable_const _).indicator a.state).sub (integrable_const _)
    have hp := div_nonneg (sub_nonneg.mpr (a.positive l).2.2) hd.le
    apply mul_le_mul_of_nonneg_left _ hp
    apply integral_mono hf (integrable_const a.raw.revenue)
    intro i
    dsimp [f]
    split <;> linarith
  · exact fun l f _ _ => (a.paid l f).property
  · intro l v w c e hv' hw
    exact add_le_add (mul_le_mul_of_nonneg_left hv' (a.positive l).1)
      (mul_le_mul_of_nonneg_left hw (a.positive l).2.1)
  · intro l v
    letI := a.prob l
    simp [data,integral_const]
    ring

def read (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p)) :
    ModelJudge.Model (Occupation p) (GPlan p) (GValue p) where
  Raw a := m.Raw (data a)
  accepts a := m.accepts (data a)
  feasible a := m.feasible (data a)
  observe a := m.observe (data a)
  value a := m.value (data a)
  sense := m.sense
theorem result (p : GParam) [MeasurableSpace p.History] :
    PlanGraph.Equivalent (read (gold p)) (read (submitted p)) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro a ha x hx
    exact ⟨x,(feas (data a) ha (valid a ha) x).mp hx,rfl,(value (data a) x).symm⟩
  · intro a ha x hx
    exact ⟨x,(feas (data a) ha (valid a ha) x).mpr hx,rfl,value (data a) x⟩
end R15
end
#print axioms R15.result
#check R15.result
