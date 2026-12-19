
/-- Enumerate precisely the members of a finite mask. -/
structure Frame (n k : Nat) where
  mask : Fin n → Bool
  coords : Fin k ≃ {i : Fin n // mask i = true}

def atNode {n k} (f : Frame n k) (j : Fin k) : Fin n := (f.coords j).val
theorem onNode {n k} (f : Frame n k) (j : Fin k) : f.mask (atNode f j) = true :=
  (f.coords j).property

theorem everyMask {n : Nat} (mask : Fin n → Bool) :
    ∃ k, ∃ f : Frame n k, f.mask = mask :=
  ⟨_, ⟨mask, (Fintype.equivFin {i : Fin n // mask i = true}).symm⟩, rfl⟩

def fullFrame (n : Nat) : Frame n n :=
  ⟨fun _ => true, ⟨fun j => ⟨j,rfl⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩⟩

theorem atAll {n k} (f : Frame n k) (P : Fin n → Prop) :
    (∀ i, f.mask i = true → P i) ↔ ∀ j, P (atNode f j) := by
  constructor
  · intro h j; exact h _ (onNode f j)
  · intro h i hi
    have a := h (f.coords.symm ⟨i,hi⟩)
    simpa [atNode] using a

theorem maskedSum {n k} (f : Frame n k) (v : Fin n → ℝ) :
    (∑ i, if f.mask i = true then v i else 0) = ∑ j, v (atNode f j) := by
  rw [← Finset.sum_filter]
  have nodes : Finset.univ.filter (fun i => f.mask i = true) = Finset.univ.image (atNode f) := by
    ext i; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro hi; exact ⟨f.coords.symm ⟨i,hi⟩, congrArg Subtype.val (f.coords.apply_symm_apply ⟨i,hi⟩)⟩
    · rintro ⟨j,rfl⟩; exact onNode f j
  rw [nodes, Finset.sum_image]
  intro i _ j _ h; exact f.coords.injective (Subtype.ext h)

def compact (p : Parameter) (k : Nat) : Parameter := {p with node := k}

def thin {p : Parameter} {k} (f : Frame p.node k) (d : Input p) : Input (compact p k) where
  candidate := d.candidate
  incoming j := d.incoming (atNode f j)
  outgoing j := d.outgoing (atNode f j)
  weight := d.weight
  edgeCost := d.edgeCost
  nodeCost j := d.nodeCost (atNode f j)
  edgeBudget := d.edgeBudget
  nodeBudget := d.nodeBudget
  coefficient := d.coefficient
  rhs := d.rhs
  travel := d.travel
  slopeOne := d.slopeOne
  slopeTwo := d.slopeTwo
  breakpoint := d.breakpoint

def restrictPlan {p : Parameter} {k} (f : Frame p.node k) (x : Plan p) : Plan (compact p k) :=
  ⟨x.flow,x.performance,x.buildEdge,fun j => x.buildNode (atNode f j)⟩

def pad {p : Parameter} {k} (f : Frame p.node k) (y : Plan (compact p k)) : Plan p :=
  ⟨y.flow,y.performance,y.buildEdge,fun i =>
    if h : f.mask i = true then y.buildNode (f.coords.symm ⟨i,h⟩) else 0⟩

def offZero {p : Parameter} {k} (f : Frame p.node k) (x : Plan p) : Prop :=
  ∀ i, f.mask i = false → x.buildNode i = 0

theorem padOff {p : Parameter} {k} (f : Frame p.node k) (y : Plan (compact p k)) :
    offZero f (pad f y) := by intro i hi; simp [pad,hi]

theorem restrictPad {p : Parameter} {k} (f : Frame p.node k) (y : Plan (compact p k)) :
    restrictPlan f (pad f y) = y := by
  cases y
  simp [restrictPlan,pad,onNode,atNode, (f.coords _).property]

theorem padRestrict {p : Parameter} {k} (f : Frame p.node k) (x : Plan p) (h : offZero f x) :
    pad f (restrictPlan f x) = x := by
  cases x with
  | mk y v e b =>
    simp only [pad,restrictPlan,Plan.mk.injEq,true_and]
    funext i
    by_cases hi : f.mask i = true
    · simp [hi,atNode]
    · simpa [hi] using (h i (by cases hh : f.mask i <;> simp_all)).symm

theorem edgeGuard (a : Bool) (z : ℝ) :
    (if a=true then z=0 ∨ z=1 else z=0) ↔ ((z=0 ∨ z=1) ∧ (a=false → z=0)) := by
  cases a <;> simp <;> tauto

theorem nodeGuard {n k} (f : Frame n k) (b : Fin n → ℝ) :
    (∀ i, if f.mask i=true then b i=0 ∨ b i=1 else b i=0) ↔
    (∀ j, b (atNode f j)=0 ∨ b (atNode f j)=1) ∧ (∀ i, f.mask i=false → b i=0) := by
  rw [← atAll f (fun i => b i=0 ∨ b i=1)]
  constructor
  · intro h; exact ⟨fun i hi => by simpa [hi] using h i, fun i hi => by simpa [hi] using h i⟩
  · rintro ⟨a,b⟩ i; cases hi : f.mask i <;> simp [hi, a i, b i]

theorem groupGuard {p : Parameter} {k} (f : Frame p.node k) (d : Input p) :
    (∀ i e, f.mask i=true ∧ (d.incoming i e=true ∨ d.outgoing i e=true) → d.candidate e=true) ↔
    validGroups (compact p k) (thin f d) := by
  change _ ↔ ∀ j e, (d.incoming (atNode f j) e=true → d.candidate e=true) ∧ (d.outgoing (atNode f j) e=true → d.candidate e=true)
  rw [← atAll f (fun i => ∀ e, (d.incoming i e=true → d.candidate e=true) ∧
                                 (d.outgoing i e=true → d.candidate e=true))]
  constructor
  · intro h i hi e
    exact ⟨fun he => h i e ⟨hi, Or.inl he⟩,fun he => h i e ⟨hi,Or.inr he⟩⟩
  · rintro h i e ⟨hi,ha|hb⟩
    · exact (h i hi e).1 ha
    · exact (h i hi e).2 hb

theorem linkGuard {p : Parameter} {k} (f : Frame p.node k) (d : Input p) (x : Plan p) :
    (∀ i a b s, (f.mask i=true ∧ d.incoming i a=true ∧ (d.incoming i b=true ∨ d.outgoing i b=true)) →
      x.flow s a ≤ x.buildEdge b + x.buildNode i) ↔
    nodeLink (compact p k) (thin f d) (restrictPlan f x) := by
  unfold nodeLink
  let Q := fun i => ∀ s a b, d.incoming i a=true →
    ((d.incoming i b=true → x.flow s a ≤ x.buildEdge b + x.buildNode i) ∧
     (d.outgoing i b=true → x.flow s a ≤ x.buildEdge b + x.buildNode i))
  change _ ↔ ∀ j, Q (atNode f j)
  rw [← atAll f Q]
  constructor
  · intro h i hi s a b ha
    exact ⟨fun hb => h i a b s ⟨hi,ha,Or.inl hb⟩, fun hb => h i a b s ⟨hi,ha,Or.inr hb⟩⟩
  · rintro h i a b s ⟨hi,ha,hb|hc⟩
    · exact (h i hi s a b ha).1 hb
    · exact (h i hi s a b ha).2 hc
