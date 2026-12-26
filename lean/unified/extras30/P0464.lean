-- P0464. Quantify over all site, item, level and road counts. The reference
-- uses the complete epigraph and imposes no extra nonnegative flow capacity.
open CompleteReliefEpigraph in
def products (d : WholeReference.Input p) (v : Scenario p) :=
  (∀ t i l, ∃ z, productRows (v.hit i l) (v.balance t i) z (-d.holding t) (d.shortage t)) ∧
  (∀ t i l, ∃ z, productRows (v.hit i l) (v.procurement t i) z
    (min 0 (d.procurement t-d.shortage t)) 0) ∧
  (∀ e l, ∃ z, productRows (v.hit (d.source e) l) (v.origin e) z (d.lowerOrigin e) 0) ∧
  (∀ e l, ∃ z, productRows (v.hit (d.target e) l) (v.destination e) z (d.lowerDest e) 0)

open CompleteReliefEpigraph in
theorem liftProducts (d : WholeReference.Input p) (v : Scenario p)
    (h : dualOK d v) : products d v := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t i l
    have a := h.2.1 t i
    exact ⟨_, (exactBinaryProduct _).mpr ⟨a.1,a.2.1,rfl⟩⟩
  · intro t i l
    have a := h.2.1 t i
    exact ⟨_, (exactBinaryProduct _).mpr ⟨a.2.2.2.2 (Fin.pos l),a.2.2.2.1,rfl⟩⟩
  · intro e l
    have a := h.2.2 e
    exact ⟨_, (exactBinaryProduct _).mpr ⟨(a.2.2 (Fin.pos l)).1,a.1,rfl⟩⟩
  · intro e l
    have a := h.2.2 e
    exact ⟨_, (exactBinaryProduct _).mpr ⟨(a.2.2 (Fin.pos l)).2,a.2.1,rfl⟩⟩

open CompleteReliefEpigraph in
theorem productZero (q : Bool) (x z : ℝ) (h : productRows q x z 0 0) :
    z = 0 ∧ x = 0 := by
  obtain ⟨a,b,rfl⟩ := (exactBinaryProduct q).mp h
  have h0 := le_antisymm b a
  exact ⟨by rw [h0,mul_zero],h0⟩

-- The old two-level obstruction holds for every positive nominal capacity
-- and every aggregate activity above one. It is not a reference constraint.
theorem noExtraFlow (capacity activity : ℝ) (hc : 0 < capacity) (ha : 1 < activity) :
    ¬ ∃ flow : ℝ, 0 ≤ flow ∧ flow ≤ capacity * (1 - activity) := by
  rintro ⟨flow,hf,h⟩
  exact (mul_neg_of_pos_of_neg hc (sub_neg.mpr ha)).not_le (hf.trans h)

open CompleteReliefEpigraph in
def rows (d : WholeReference.Input p) (a : WholeReference.Plan p) :=
  (∀ t i, 0 ≤ a.stock t i) ∧
  (∀ i, (∑ t, d.storing t*a.stock t i) ≤ d.space i*bit (a.opens i)) ∧
  ∀ v, dualOK d v ∧ products d v → inner d a v ≤ a.allowance

theorem rowGold (d : Input p) (x : Plan p) (_ : (model p).accepts d) :
    (model p).feasible d x ↔ rows d x := by
  constructor
  · exact fun hx => ⟨hx.1,hx.2.1,fun v h => hx.2.2 v h.1⟩
  · exact fun hx => ⟨hx.1,hx.2.1,fun v h => hx.2.2 v ⟨h,liftProducts d v h⟩⟩

def score (d : Input p) (x : Plan p) := (model p).value d x
theorem scoreGold (d : Input p) (x : Plan p) (_ : (model p).accepts d) :
    (model p).value d x = score d x := rfl

-- Parametric version of the former two-node, one-arc optimality witness.
-- It applies to arbitrary dimensions and costs. Only this supplementary
-- optimization theorem uses the zero-support hypotheses.
namespace Boundary
open CompleteReliefEpigraph
def zeroPlan (q : WholeReference.Parameter) : WholeReference.Plan q :=
  ⟨fun _ => false,fun _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,
   fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,0⟩

def nullScenario (q : WholeReference.Parameter) : Scenario q :=
  ⟨fun _ _ => false,fun _ _ => false,fun _ _ _ => false,fun _ _ _ => false,
   fun _ _ => false,fun _ _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0⟩

structure Flat (d : WholeReference.Input p) : Prop where
  levels : 0 < p.levels
  demand : ∀ t i l, d.demand t i l = ⟨0,0,0⟩
  supply : ∀ t i l, d.supply t i l = ⟨0,0,0⟩
  use : ∀ i l, d.usability i l = ⟨0,0,0⟩
  occur : ∀ i l, d.occurrence i l = 0
  roads : ∀ e l, d.available e l = ⟨0,0,0⟩
  bounds : ∀ e, d.lowerOrigin e = 0 ∧ d.lowerDest e = 0

theorem attained (d : WholeReference.Input p) (hd : supportOK d) (h : Flat d) :
    dualOK d (nullScenario p) := by
  refine ⟨?_,?_,?_⟩
  · intro t e
    simpa [nullScenario] using hd.2.2.2.1 t e
  · intro t i
    obtain ⟨_,_,a,b,c,f⟩ := hd.2.1 t
    simpa [nullScenario] using
      (show -d.holding t ≤ 0 ∧ 0 ≤ d.shortage t ∧ 0 ≤ d.procurement t ∧ (0:ℝ) ≤ 0 ∧
        (0 < p.levels → min 0 (d.procurement t-d.shortage t) ≤ 0) from
        ⟨neg_nonpos.mpr c,f,a.trans b.le,le_rfl,fun _ => min_le_left _ _⟩)
  · intro e
    simp [nullScenario,(h.bounds e).1,(h.bounds e).2]

theorem ref10_opt (d : WholeReference.Input p) (hd : supportOK d) (h : Flat d) :
    (WholeReference.model p).feasible d (zeroPlan p) ∧
    (WholeReference.model p).value d (zeroPlan p) = 0 ∧
    ∀ a, (WholeReference.model p).feasible d a → 0 ≤ (WholeReference.model p).value d a := by
  refine ⟨⟨fun _ _ => le_rfl,?_,?_⟩,?_,?_⟩
  · intro i
    simp [zeroPlan,bit]
  · intro v hv
    have axis (e : E p) := (hv.2.2 e).2.2 h.levels
    have orig (e : E p) : v.origin e = 0 := le_antisymm (hv.2.2 e).1
      ((h.bounds e).1 ▸ (axis e).1)
    have dest (e : E p) : v.destination e = 0 := le_antisymm (hv.2.2 e).2.1
      ((h.bounds e).2 ▸ (axis e).2)
    simp [inner,zeroPlan,h.demand,h.supply,h.use,h.roads,endpoint,orig,dest]
  · simp [WholeReference.model,CompleteReliefEpigraph.model,zeroPlan,bit]
  · intro a ha
    have hδ := ha.2.2 _ (attained d hd h)
    simp [inner,h.demand,h.supply,h.use,h.roads,endpoint,nullScenario,bit] at hδ
    have hb (i : I p) : 0 ≤ bit (a.opens i) := by cases e : a.opens i <;> simp [bit,e]
    have hopen : 0 ≤ ∑ i, d.openCost i*bit (a.opens i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hd.1 i).1 (hb i)
    have hstock : 0 ≤ ∑ t, ∑ i, d.acquisition t*a.stock t i :=
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun i _ =>
        mul_nonneg (hd.2.1 t).2.2.1 (ha.1 t i)
    simpa [WholeReference.model,CompleteReliefEpigraph.model,h.demand,h.supply,h.use,h.roads,h.occur]
      using add_nonneg (add_nonneg hopen hstock) hδ

end Boundary
