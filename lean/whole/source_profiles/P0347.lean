namespace ConflictProfile
open WholeReference PlanGraph ParcelPairs
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Parameter} {d : Input p}

/-- Only diagonal or reverse pairs in the same zone can be missing.
    The residual conditions are exact even for directed distance data. -/
def residual (d : Input p) (x : Plan p) : Prop :=
  ∀ z r i j, j ≤ i → d.home i = z → d.home j = z →
    d.distance i j > d.distanceLimit →
      bit (x.deliver i z r) + bit (x.deliver j z r) ≤ 1

theorem exactConstraints (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x ∧ residual d x := by
  constructor
  · rintro ⟨count,assign,large,other,capacity,work,dist⟩
    exact ⟨⟨assign,other,large,capacity,fun z r i j h => dist z r i j h.2.2.2,work,count⟩,
       fun z r i j _ _ _ => dist z r i j⟩
  · rintro ⟨h,m⟩
    refine ⟨h.2.2.2.2.2.2,h.1,h.2.2.1,h.2.1,h.2.2.2.1,h.2.2.2.2.2.1,?_⟩
    intro z r i j hd
    by_cases hi : z = d.home i
    · by_cases hj : z = d.home j
      · rcases lt_or_ge i j with lt|ge
        · exact h.2.2.2.2.1 z r i j ⟨lt,hi.symm,hj.symm,hd⟩
        · exact m z r i j ge hi.symm hj.symm hd
      · rw [h.2.1 j z r hj,show bit false = 0 by rfl,add_zero]
        exact unit _
    · rw [h.2.1 i z r hi,show bit false = 0 by rfl,zero_add]
      exact unit _

theorem graph (d : Input p) (x : Plan p) (v : Value p) :
    Reachable (model p) d x v ↔ Reachable (submitted p) d x v ∧ residual d x := by
  constructor
  · rintro ⟨y,hy,eq,hv⟩
    change y = x at eq
    subst y
    obtain ⟨h,m⟩ := (exactConstraints x).mp hy
    exact ⟨⟨x,h,rfl,(objective x h).symm.trans hv⟩,m⟩
  · rintro ⟨⟨y,h,eq,hv⟩,m⟩
    change y = x at eq
    subst y
    exact ⟨x,(exactConstraints x).mpr ⟨h,m⟩,rfl,(objective x h).trans hv⟩

theorem criterion (d : Input p) :
    (∀ x v, Reachable (model p) d x v ↔ Reachable (submitted p) d x v) ↔
    (∀ x, (submitted p).feasible d x → residual d x) := by
  constructor
  · intro h x hx
    exact ((graph d x _).mp ((h _ _).mpr ⟨x,hx,rfl,rfl⟩)).2
  · intro h x v
    rw [graph]
    refine ⟨And.left,fun r => ⟨r,?_⟩⟩
    obtain ⟨y,hy,eq,_⟩ := r
    change y = x at eq
    subst y
    exact h x hy

/-- Numeric symmetry and a nonnegative limit are unnecessary. Only
    threshold crossings involving a pair in the same zone matter. -/
def compatible (d : Input p) : Prop :=
  (∀ i, d.distance i i ≤ d.distanceLimit) ∧
  ∀ i j, j < i → d.home i = d.home j → d.distanceLimit < d.distance i j →
    d.distanceLimit < d.distance j i

theorem extendsLaw (h : Law d) : compatible d := by
  refine ⟨fun i => (h.diagonal i).le.trans h.limit,?_⟩
  intro i j _ _ gt
  rwa [h.symmetric]

theorem widened (d : Input p) (c : compatible d) :
    ∀ x v, Reachable (model p) d x v ↔ Reachable (submitted p) d x v := by
  apply (criterion d).mpr
  intro x h z r i j le hi hj gt
  rcases lt_or_eq_of_le le with lt|eq
  · rw [add_comm]
    exact h.2.2.2.2.1 z r j i ⟨lt,hj,hi,c.2 i j lt (hi.trans hj.symm) gt⟩
  · subst j
    exact False.elim (not_lt_of_ge (c.1 i) gt)

abbrev directed : Parameter := ⟨2,1,fun _ => 1⟩
def sample : Input directed :=
  ⟨fun _ => 0,fun _ => 1,fun _ => 1,2,2,
   fun i j => if i = j then 0 else if i < j then 1 else 2,
   1,1,2,1,1,1,1⟩
def together : Plan directed := ⟨fun _ => false,fun _ _ _ => true,fun _ _ => true,1⟩

/-- Unlike the original diagonal test, this example has zero self-distance
    and strictly positive distinct-pair costs. It concerns directed data only. -/
theorem directedGap : (model directed).accepts sample ∧
    (∀ i, sample.distance i i = 0) ∧
    (∀ i j, i ≠ j → 0 < sample.distance i j) ∧
    (submitted directed).feasible sample together ∧
    ¬ (∀ x v, Reachable (model directed) sample x v ↔ Reachable (submitted directed) sample x v) := by
  have cand : (submitted directed).feasible sample together := by
    dsimp only [submitted,directed,sample,together]
    norm_num [Parcel,Zone,Robot,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
    all_goals intro pos; rw [if_pos pos]
  refine ⟨trivial,by simp [sample],?_,cand,?_⟩
  · intro i j ne
    simp only [sample,if_neg ne]
    split <;> norm_num
  · intro h
    have bad := (criterion sample).mp h together cand 0 0 1 0 (by decide) rfl rfl
      (by change (1:ℝ) < (if (1:Fin 2) = 0 then 0 else if (1:Fin 2) < 0 then 1 else 2); norm_num)
    norm_num [together,bit] at bad
end
end ConflictProfile
#print axioms ConflictProfile.exactConstraints
#print axioms ConflictProfile.graph
#print axioms ConflictProfile.criterion
#print axioms ConflictProfile.extendsLaw
#print axioms ConflictProfile.widened
#print axioms ConflictProfile.directedGap
