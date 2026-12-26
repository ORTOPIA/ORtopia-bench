import Upgrade

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
variable {p : GParam}
open Carrier
set_option maxRecDepth 6200
set_option maxHeartbeats 5800000
-- Check only entries corresponding to legal arcs. Off-network padding can be arbitrary.
def inputCheck (d : Input p) : Prop := ∃ D : ℝ, 0 ≤ D ∧
  (∀ i j, d.roadArc i j = true → d.roadTime i j ≤ D) ∧
  (∀ i c, d.launch i c = true → d.airTime i c ≤ D) ∧
  (∀ c j, d.land c j = true → d.airTime j c ≤ D) ∧
  (Fintype.card (Node p) : ℝ) * D ≤ d.bigM
def horizon (d : Input p) : Prop :=
  ∀ x : Plan p, (model p).feasible d x → ∀ k (i : Road p) t,
    PathTime d (x k) (.inl i) t → t ≤ d.bigM
def reference (p : GParam) := {fleet p with
  accepts := fun d => legal d ∧ horizon d}
lemma certified (d : Input p) (hd : inputCheck d) : horizon d := by
  apply (roadsOnly d).mp
  intro x hx k
  let r := x k
  have h : routeOk d r := hx.1 k
  have instant := respects d r h
  obtain ⟨D,nn,tr,fly,land,top⟩ := hd
  have bo := h.2.2.2.2.2.2.2.2.1
  let S := Finset.univ.image r.clock
  have mem (i : Node p) : r.clock i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have ok : ∀ a ∈ S,0 ≤ a := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact (bo i).1
  obtain ⟨f,hf,w⟩ := compress S D nn ok
  have ft (i) := hf (r.clock i) (mem i)
  have sz : (S.card:ℝ) ≤ Fintype.card (Node p) := by
    exact_mod_cast (show S.card ≤ Fintype.card (Node p) by simpa using (Finset.card_image_le (s:=Finset.univ) (f:=r.clock)))
  have up (i) := (ft i).2.2.trans ((mul_le_mul_of_nonneg_right sz nn).trans top)
  have mp : 0 ≤ d.bigM := (ft (.inl (depot p))).1.trans (up _)
  have transfer (i j : Node p) (t : ℝ) (e : t ≤ D) (l : r.clock i + t ≤ r.clock j) :
      f (r.clock i) + t ≤ f (r.clock j) := by
    rcases le_total (r.clock i) (r.clock j) with y|y
    · have z := le_trans (le_min (show t ≤ r.clock j-r.clock i by linarith) e) (w _ (mem i) _ (mem j) y).1
      linarith
    · linarith [(w _ (mem j) _ (mem i) y).2]

  refine ⟨fun i => f (r.clock i),⟨fun i => (ft i).1,?_⟩,fun i => up _⟩
  intro i j z edge
  have lift := instant.2 i j z edge
  apply transfer i j z _ lift
  have discount (t : ℝ) (a : Bool) (e : t ≤ D) : t - d.bigM*(1-bit a) ≤ D := by
    have e₁ : bit a ≤ 1 := by cases a <;> norm_num [bit]
    exact (sub_le_self _ (mul_nonneg mp (sub_nonneg.mpr e₁))).trans e
  cases edge with
  | truck i j ht => exact discount _ _ (tr i j ht)
  | ride i j _ ht => exact discount _ _ (tr i j ht)
  | launch i c _ ht => exact discount _ _ (fly i c ht)
  | land c j _ ht => exact discount _ _ (land c j ht)
  | both i j c u _ _ =>
    have bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> norm_num [bit]
    apply le_trans _ nn
    apply neg_nonpos.mpr
    apply mul_nonneg mp
    linarith [bit_le (r.drone u (.inl i) (.inr c)), bit_le (r.drone u (.inr c) (.inl j))]
lemma graph (p : GParam) : PlanGraph.Equivalent (reference p) (reform p) := by
  refine ⟨rfl,?_⟩
  intro d hd
  exact (wider p).2 d ⟨hd.1,(roadsOnly d).mpr hd.2⟩
theorem result (p : GParam) : PlanGraph.Equivalent (reference p) (reform p) ∧
    (∀ d : Input p, inputCheck d → horizon d) ∧ ¬ horizon dataX := by
  refine ⟨graph p,certified,?_⟩
  intro h
  obtain ⟨x,hx,_⟩ := ((graph par).2 dataX ⟨good,h⟩ _ _).mp ⟨plan,yes,rfl,rfl⟩
  exact noneOK x hx
end R15
end
#check R15.result
#print axioms R15.result
