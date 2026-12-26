namespace Waiting
variable {p : GParam}
abbrev tape (d : GInput p) (f g : p.History → ℝ) :=
  fun i => d.arrivalSumTo i f - d.timeIntegralTo i g

/-- Unrelated to a particular policy. A strict-prefix arrival tape is
left continuous. With nonnegative outflow it cannot increase past
the balance just after the most recent strictly positive input. -/
structure Laws (d : GInput p) : Prop where
  prefixLimit : ∀ f g, (∀ i, g i = 0 ∨ g i = 1) →
    d.pre (tape d f g) = tape d f g
  lastCredit : ∀ f g, (∀ i, 0 ≤ g i) → ∀ j, tape d f g j ≤ 0 ∨
    ∃ i, 0 < f i ∧ tape d f g j ≤ tape d f g i + f i
  threshold : ∃ L, 0 < L ∧ d.waitCost L = d.usage d.cap
  costs : ∀ a b, 0 ≤ a → a < b → d.waitCost a < d.waitCost b
  utilities : ∀ a, 0 ≤ a → a ≤ d.cap → d.usage a ≤ d.usage d.cap
  tail : ∀ f g, (∀ t, 0 < t → f t = g t) → d.limitInferior f = d.limitInferior g

def duration (d : GInput p) (q : ℝ) :=
  if q < d.marginal d.cap then d.cap else d.inverse q

def enter (d : GInput p) (x : GPlan p) (i : p.History) :=
  let t := duration d (x.price i)
  if d.usage t - x.price i * t - d.waitCost (d.pre x.work i) ≥ 0 then t else 0

theorem feas (d : GInput p) (ha : (gold p).accepts d) (h : Laws d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨⟨pr,ad,w0⟩,bound,eq⟩
    obtain ⟨L,hl,e⟩ := h.threshold
    let g := fun i => if d.pre x.work i > 0 then (1:ℝ) else 0
    have a : x.work = tape d (enter d x) g := funext eq
    have b : d.pre x.work = x.work := by
      rw [a]
      apply h.prefixLimit
      intro i; dsimp only [g]; split <;> simp
    have cap := ha.1.2.1
    have credit (i) (hi : 0 < enter d x i) : x.work i + enter d x i ≤ L + d.cap := by
      have hd : 0 ≤ duration d (x.price i) ∧ duration d (x.price i) ≤ d.cap := by
        unfold duration
        split
        · exact ⟨cap.le,le_rfl⟩
        · next hq =>
            have hw := ha.2.2 _ ⟨le_of_not_gt hq,(bound i).2.1⟩
            exact ⟨hw.1,hw.2.1⟩
      unfold enter at hi ⊢
      dsimp only at hi ⊢
      split at hi
      · next hc =>
          rw [if_pos hc]
          rw [b] at hc
          apply add_le_add _ hd.2
          by_contra hn
          have j := h.costs L _ hl.le (lt_of_not_ge hn)
          have u := h.utilities _ hd.1 hd.2
          have nn := mul_nonneg (bound i).1 hd.1
          linarith
      · exact False.elim ((lt_irrefl _) hi)
    have upper (i) : x.work i ≤ L + d.cap := by
      have n : ∀ j, 0 ≤ g j := by intro j; dsimp only [g]; split <;> norm_num
      rcases h.lastCredit (enter d x) g n i with z|⟨j,hj,le⟩
      · rw [← a] at z; exact z.trans (add_nonneg hl.le cap.le)
      · rw [← a] at le; exact le.trans (credit j hj)
    refine ⟨⟨pr,ad,fun i => ⟨(bound i).1,(bound i).2.1⟩⟩,
      ⟨by rw [← b]; exact w0,w0⟩,?_,L,hl,e,?_⟩
    · intro i
      refine ⟨(congrFun b i).symm,?_⟩
      have he := eq i
      rw [b] at he ⊢
      exact he
    · intro i
      change 0 ≤ d.pre x.work i ∧ d.pre x.work i ≤ L + d.cap ∧
        d.pre x.work i + enter d x i ≤ L + d.cap
      rw [b]
      refine ⟨(bound i).2.2,upper i,?_⟩
      by_cases j : 0 < enter d x i
      · exact credit i j
      · exact (add_le_of_nonpos_right (le_of_not_gt j)).trans (upper i)
  · rintro ⟨⟨pr,ad,q⟩,⟨_,w0⟩,eq,⟨L,_,_,bound⟩⟩
    have b : x.work = d.pre x.work := funext fun i => (eq i).1
    refine ⟨⟨pr,ad,w0⟩,fun i => ⟨(q i).1,(q i).2,?_⟩,?_⟩
    · rw [b]; exact (bound i).1
    · intro i
      have he := (eq i).2
      rw [← b] at he ⊢
      exact he
end Waiting

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ Waiting.Laws d} (submitted p) := by
  have price (d : GInput p) (h : Waiting.Laws d) (x : GPlan p) :
      (gold p).value d x = (submitted p).value d x := by
    apply h.tail
    intro t ht; exact (if_pos ht).symm
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x,(Waiting.feas d h.1 h.2 x).mp hx,rfl,(price d h.2 x).symm⟩
  · exact fun d h x hx => ⟨x,(Waiting.feas d h.1 h.2 x).mpr hx,rfl,price d h.2 x⟩
end
#print axioms effective
