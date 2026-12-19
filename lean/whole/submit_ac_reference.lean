-- Included after the imports in the P0176 grading module.
-- Recover the paper's two independent branch-flow decisions and prove
-- that eliminating their defining equations yields the frozen reference.
namespace ACExpanded
structure Raw (p : Parameter) where
  plan : Plan p
  active : Edge p → ℝ
  reactive : Edge p → ℝ

def rows {p : Parameter} (d : Input p) (x : Plan p) (active reactive : Edge p → ℝ) : Prop :=
  (∀ i, if d.generator i then d.lowerP i ≤ x.generateP i ∧ x.generateP i ≤ d.upperP i ∧
    d.lowerQ i ≤ x.generateQ i ∧ x.generateQ i ≤ d.upperQ i
    else x.generateP i = 0 ∧ x.generateQ i = 0) ∧
  (∀ i, (d.lowerV i)^2 ≤ magnitudeSq x i ∧ magnitudeSq x i ≤ (d.upperV i)^2) ∧
  (∀ i, x.generateP i - d.demandP i = d.shuntG i * magnitudeSq x i +
    ∑ a, if d.fromBus a = i then active a else 0) ∧
  (∀ i, x.generateQ i - d.demandQ i = -d.shuntH i * magnitudeSq x i +
    ∑ a, if d.fromBus a = i then reactive a else 0) ∧
  (∀ a, (active a)^2 + (reactive a)^2 ≤ (d.thermal a)^2 ∧
    d.minAngleTangent a * dotV d x a ≤ crossV d x a ∧
    crossV d x a ≤ d.maxAngleTangent a * dotV d x a ∧ 0 ≤ dotV d x a)

def expanded (p : Parameter) : Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Raw p
  accepts := (WholeReference.model p).accepts
  feasible := fun d y => rows d y.plan y.active y.reactive ∧
    (∀ a, y.active a = flowP d y.plan a) ∧ (∀ a, y.reactive a = flowQ d y.plan a)
  observe := fun _ y => y.plan
  value := fun d y => (WholeReference.model p).value d y.plan
  sense := .min

theorem bridge (p : Parameter) : Reformulation.Obligations (WholeReference.model p) (expanded p) := by
  refine ⟨rfl, fun _ => Iff.rfl, ?_, ?_⟩
  · intro d _ x hx
    exact ⟨⟨x, flowP d x, flowQ d x⟩, ⟨hx, fun _ => rfl, fun _ => rfl⟩, rfl, rfl⟩
  · intro d _ y hy
    obtain ⟨hrows, ha, hr⟩ := hy
    refine ⟨y.plan, ?_, rfl, rfl⟩
    change rows d y.plan (flowP d y.plan) (flowQ d y.plan)
    have hpa : y.active = flowP d y.plan := funext ha
    have hqr : y.reactive = flowQ d y.plan := funext hr
    exact (congrArg₂ (rows d y.plan) hpa hqr).mp hrows
end ACExpanded
