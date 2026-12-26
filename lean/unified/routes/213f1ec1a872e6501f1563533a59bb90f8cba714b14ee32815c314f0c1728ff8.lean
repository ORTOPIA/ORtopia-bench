import Proof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace R14
open WasteTwoDay Trips
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
variable {p : Parameter}
def pathEdges {α : Type} (a : α) (b : List α) := (a::b).zip b
theorem chain {α : Type} (b c v w : α) (n : ℕ) (a : α) (f : Fin n → α) :
    (v,w) ∈ pathEdges a (List.ofFn f ++ [b,c]) ↔
    ((n = 0 ∧ v=a ∧ w=b) ∨
     (∃ i, i.val=0 ∧ v=a ∧ w=f i) ∨
     (∃ i j : Fin n, j.val = i.val + 1 ∧ v=f i ∧ w=f j) ∨
     (∃ i, i.val+1=n ∧ v=f i ∧ w=b) ∨ (v=b ∧ w=c)) := by
  induction n generalizing a with
  | zero => simp [pathEdges]
  | succ n ih =>
    rw [List.ofFn_succ,List.cons_append]
    change (v,w) ∈ (a,f 0)::pathEdges (f 0) (List.ofFn (fun i => f i.succ) ++ [b,c]) ↔ _
    rw [List.mem_cons,ih]
    simp [Fin.exists_fin_succ]
    rw [eq_comm (a:=n) (b:=0)]
    simp only [or_assoc,or_left_comm,or_comm]
def active (x : Plan p) (t : Bool) (a b : Node p) := (a,b) ∈ arcs x t
theorem edges (x : Plan p) (t : Bool) (v w : Node p) :
    active x t v w ↔ ((∃ i : Bin p, i.val=0 ∧ v=depot t ∧ w=point (x.order t i)) ∨
     (∃ i j : Bin p, j.val=i.val+1 ∧ v=point (x.order t i) ∧ w=point (x.order t j)) ∨
     (∃ i : Bin p, i.val+1=p.points ∧ v=point (x.order t i) ∧ w=unload (x.disposal t)) ∨
     (v=unload (x.disposal t) ∧ w=depot (!t))) := by
  have h := chain (unload (x.disposal t)) (depot (!t)) v w p.points (depot t)
    (fun i => point (x.order t i))
  simpa only [Nat.ne_of_gt p.points_pos, false_and, false_or] using h
theorem diff {x : Plan p} {t : Bool} {a b : Node p} (h : active x t a b) : a ≠ b := by
  rcases (edges x t a b).mp h with ⟨i,_,rfl,rfl⟩|⟨i,j,hj,rfl,rfl⟩|⟨i,_,rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [depot,point]
  · simp only [point,ne_eq,Sum.inr.injEq,Sum.inl.injEq,Equiv.apply_eq_iff_eq]
    intro eq
    subst j
    omega
  · simp [point,unload]
  · simp [depot,unload]
theorem pathNodup {α : Type} (xs ys : List α) (h : xs.Nodup) : (xs.zip ys).Nodup := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      rw [List.nodup_cons] at h
      exact List.nodup_cons.mpr ⟨fun q => h.1 (List.mem_zip q).1, ih _ h.2⟩
theorem uniqueEdges (x : Plan p) (t : Bool) : (arcs x t).Nodup := by
  apply pathNodup
  rw [route,List.nodup_cons]
  constructor
  · simp [List.mem_ofFn,Set.mem_range,point,unload,depot]
  apply List.Nodup.append
  · apply List.nodup_ofFn_ofInjective
    intro i j h
    simpa [point] using h
  · simp [unload,depot]
  · intro a ha hb
    obtain ⟨i,rfl⟩ := (List.mem_ofFn _ a).mp ha
    simp [point,unload,depot] at hb
theorem distance (d : Input p) (x : Plan p) (t : Bool) :
    (∑ a, ∑ b, if active x t a b then d.distance a b else 0) =
      ((arcs x t).map (fun e => d.distance e.1 e.2)).sum := by
  let g := fun e : Node p × Node p => d.distance e.1 e.2
  change _ = ((arcs x t).map g).sum
  rw [← List.sum_toFinset g (uniqueEdges x t)]
  let f := fun z : Node p × Node p => if active x t z.1 z.2 then g z else 0
  have eq : ∑ z ∈ (arcs x t).toFinset, g z = ∑ z : Node p × Node p, f z := by
    trans ∑ z ∈ (arcs x t).toFinset, f z
    · apply Finset.sum_congr rfl
      rintro ⟨a,b⟩ hab
      exact (if_pos (show active x t a b from List.mem_toFinset.mp hab)).symm
    · apply Finset.sum_subset (Finset.subset_univ _)
      rintro ⟨a,b⟩ _ hab
      exact if_neg (show ¬active x t a b from fun h => hab (List.mem_toFinset.mpr h))
  rw [eq,Fintype.sum_prod_type]
theorem nodeMem (x : Plan p) (t : Bool) (a : Node p) :
    a ∈ route x t ↔ (((a=depot t ∨ a=depot (!t)) ∨ a=unload (x.disposal t)) ∨ ∃ i, a=point i) := by
  have q : a ∈ List.ofFn (fun i => point (x.order t i)) ↔ ∃ i, a=point i := by
    rw [List.mem_ofFn]
    exact ⟨fun ⟨i,h⟩ => ⟨_,h.symm⟩,fun ⟨i,h⟩ => ⟨(x.order t).symm i,by simp [h]⟩⟩
  simp only [route,List.mem_cons,List.mem_append,q,List.not_mem_nil,or_false]
  tauto
def cargo (d : Input p) (x : Plan p) (t : Bool) : Node p → ℝ
  | .inr (.inl i) => partialLoad x (pickup d x) t (((x.order t).symm i).val+1)
  | _ => 0
def add (d : Input p) (x : Plan p) (t : Bool) (v : Node p) : ℝ :=
  ∑ i, if v = point i then pickup d x t i else 0
theorem inc (d : Input p) (x : Plan p) (t : Bool) (i : Bin p) :
    partialLoad x (pickup d x) t (i.val+1) = partialLoad x (pickup d x) t i.val + pickup d x t (x.order t i) := by
  have e : pickup d x t (x.order t i) = ∑ j : Bin p, if j=i then pickup d x t (x.order t j) else 0 := by simp
  rw [e]
  unfold partialLoad
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j.val i.val with h|h|h
  · simp [h,show j.val < i.val+1 by omega,show j≠i by intro e; subst j;omega]
  · have he := Fin.ext h
    subst j
    simp
  · simp [show ¬j.val < i.val by omega, show ¬j.val < i.val+1 by omega,show j≠i by intro e; subst j;omega]
theorem atPoint (d : Input p) (x : Plan p) (t : Bool) (i : Bin p) :
    cargo d x t (point (x.order t i)) = partialLoad x (pickup d x) t i.val + pickup d x t (x.order t i) := by
  simp [point,cargo,inc]
theorem sumAt (d : Input p) (x : Plan p) (t : Bool) (i : Bin p) :
    add d x t (point i) = pickup d x t i := by
  simp [add,point]
theorem bounds (d : Input p) (x : Plan p) (t : Bool) (v : Node p) :
    add d x t v ≤ cargo d x t v ∧ cargo d x t v ≤ load d x t := by
  have hz : 0 ≤ load d x t := le_trans (loaded d x t 0).1 (loaded d x t 0).2
  rcases v with b|i|j
  · simp [cargo,add,point,hz]
  · obtain ⟨k,rfl⟩ := (x.order t).surjective i
    change add d x t (point _) ≤ cargo d x t (point _) ∧ _
    constructor
    · rw [atPoint,sumAt]
      exact le_add_of_nonneg_left (loaded d x t _).1
    · exact (loaded d x t _).2
  · simp [cargo,add,point,hz]
theorem step (d : Input p) (x : Plan p) (t : Bool) (a b : Node p)
    (hb : ¬ ∃ j, b=unload j) (hab : active x t a b) :
    cargo d x t a + add d x t b ≤ cargo d x t b := by
  rcases (edges x t a b).mp hab with ⟨i,h,rfl,rfl⟩|⟨i,j,hj,rfl,rfl⟩|⟨i,_,rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [atPoint,sumAt,h]
    simp [partialLoad,cargo,depot]
  · rw [atPoint d x t j,sumAt,hj]
    simp [cargo,point]
  · exact (hb ⟨_,rfl⟩).elim
  · simp [cargo,add,depot,unload,point]
theorem fullLoad (d : Input p) (x : Plan p) (t : Bool) (c : Node p → ℝ)
    (hc : ∀ i, c (point i) ≥ pickup d x t i ∧ c (point i) ≤ d.truckCapacity)
    (hs : ∀ i j : Bin p, j.val=i.val+1 →
      c (point (x.order t i)) + pickup d x t (x.order t j) ≤ c (point (x.order t j))) :
    load d x t ≤ d.truckCapacity := by
  have lim (n : ℕ) (hn : n < p.points) :
      partialLoad x (pickup d x) t (n+1) ≤ c (point (x.order t ⟨n,hn⟩)) := by
    induction n with
    | zero =>
      rw [inc d x t (⟨0,hn⟩ : Bin p)]
      simpa [partialLoad] using (hc (x.order t ⟨0,hn⟩)).1
    | succ n ih =>
      rw [inc d x t (⟨n+1,hn⟩ : Bin p)]
      exact le_trans (add_le_add (ih (by omega)) (le_refl _)) (hs ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl)
  have hp := p.points_pos
  have u := (lim (p.points-1) (by omega)).trans (hc _).2
  rwa [Nat.sub_add_cancel hp,unloadFull] at u
abbrev Raw (p : Parameter) := Plan p × (Bool → Bin p → ℝ) × (Bool → Node p → ℝ) × (Bool → Node p → Node p → Prop)
def liftPlan (d : Input p) (x : Plan p) : Raw p := (x,pickup d x,cargo d x,active x)
theorem forward (d : Input p) (x : Plan p) (h : feasible d x) :
    (submitted p).feasible d (liftPlan d x) := by
  have source := encode d x h
  refine ⟨edges x,?_,?_,?_,?_,?_,?_,fun t => (source t).2.2.1⟩
  · intro t i
    have q := quantity d x t i
    exact ⟨q.1, sub_nonneg.mpr q.2.2.2,rfl,q.2.1,q.2.2.1⟩
  · intro t i
    have q := bounds d x t (point i)
    rw [sumAt] at q
    exact ⟨q.1,q.2.trans (h t).1⟩
  · exact fun _ => ⟨fun _ => rfl,rfl,le_rfl⟩
  · intro t a b hb
    change cargo d x t a + add d x t b ≤ cargo d x t b + if ¬ active x t a b then d.truckCapacity else 0
    split
    · have l := (bounds d x t a).2.trans (h t).1
      have r := (bounds d x t b).1
      linarith
    · rename_i ok
      rw [add_zero]
      exact step d x t a b hb.2 (not_not.mp ok)
  · intro t a b _
    change x.start t a + d.service a + d.travel t a b ≤ x.start t b + if ¬ active x t a b then
      d.latest a + d.service a + d.travel t a b else 0
    split
    · linarith [((h t).2.2.1 a).2.1,((h t).2.2.1 b).1]
    · rename_i ok
      rw [add_zero]
      exact (h t).2.2.2 (a,b) (not_not.mp ok)
  · intro t v
    obtain ⟨pos,b,zero⟩ := (h t).2.2.1 v
    refine ⟨pos,?_⟩
    split
    · exact b
    · rename_i off
      exact (zero (fun hm => off ((nodeMem x t v).mp hm))).le
theorem aux {d : Input p} {z : Raw p} (h : (submitted p).feasible d z) :
    z.2.1 = pickup d z.1 ∧ z.2.2.2 = active z.1 := by
  constructor
  · funext t i
    exact (h.2.1 t i).2.2.1
  · funext t a b
    exact propext ((h.1 t a b).trans (edges z.1 t a b).symm)
theorem backward (d : Input p) (z : Raw p) (h : (submitted p).feasible d z) : feasible d z.1 := by
  have he := aux h
  rcases z with ⟨x,q,c,e⟩
  change q = pickup d x ∧ e = active x at he
  obtain ⟨rfl,rfl⟩ := he
  obtain ⟨_,_,hc,_,hl,ht,hw,hz⟩ := h
  intro t
  refine ⟨fullLoad d x t (c t) (hc t) ?_,(hz t).2,?_,?_⟩
  · intro i j hj
    have arc := (edges x t _ _).mpr (Or.inr (Or.inl ⟨i,j,hj,rfl,rfl⟩))
    have l := hl t _ _ ⟨diff arc,by simp [point,unload]⟩
    change c t _ + add d x t (point _) ≤ c t _ + if ¬ active x t _ _ then d.truckCapacity else 0 at l
    rw [sumAt,if_neg (not_not.mpr arc),add_zero] at l
    exact l
  · intro v
    obtain ⟨a,b⟩ := hw t v
    refine ⟨a,?_,?_⟩
    · split at b
      · exact b
      · exact b.trans (d.windows v)
    · intro hv
      split at b
      · rename_i hm
        exact (hv ((nodeMem x t v).mpr hm)).elim
      · exact le_antisymm b a
  · rintro ⟨a,b⟩ hab
    have l := ht t a b (diff hab)
    split at l
    · rename_i hn
      exact (hn hab).elim
    · rw [add_zero] at l
      exact l
theorem price (d : Input p) (z : Raw p) (h : (submitted p).feasible d z) :
    (submitted p).value d z = (gold p).value d z.1 := by
  have q := aux h
  have r := objective (encode d z.1 (backward d z h))
  change expense d (record d z.1) = (gold p).value d z.1 at r
  rw [← r]
  rcases z with ⟨x,y,c,a⟩
  change y = pickup d x ∧ a = active x at q
  obtain ⟨rfl,rfl⟩ := q
  let m := record d x
  change
    (∑ t : Bool,
      ((d.fixedCost + d.distanceRate * (∑ a, ∑ b, if active x t a b then d.distance a b else 0)
      + d.timeRate * duration x t) +
      d.psi*(∑ i,d.detour t i)/(p.points:ℝ)*Trips.failure d m t)) +
    (∑ t : Bool, ∑ i, overflowTerm d x t i) = expense d m
  simp only [distance,Finset.sum_add_distrib,expense,routing,m,record]
  ring
theorem direct : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨liftPlan d x,forward d x h,rfl,price d _ (forward d x h)⟩
  · intro d _ z h
    exact ⟨z.1,backward d z h,rfl,(price d z h).symm⟩
end R14
end
#print axioms R14.direct
#check R14.direct

