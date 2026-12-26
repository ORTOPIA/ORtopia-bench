-- The policy is public. Preserve also all of its in-horizon quotations,
-- sales and stocks simultaneously, up to one common null set.
def same36 (a : Data p) (x y : GPlan p) : Prop :=
  x.rule = y.rule ∧ ∀ᵐ w ∂a.μ, ∀ t : Nat, t < p.nSeason*p.nPeriod →
    x.quoted w t = y.quoted w t ∧ (x.sold w t ↔ y.sold w t) ∧ x.stock w t = y.stock w t

theorem operator36 (z : Data p) (x y : GPlan p)
    (hx : (gold p).feasible (read z) x) (hy : (gold p).feasible (read z) y)
    (r : x.rule = y.rule) : same36 z x y := by
  have h := laws z
  refine ⟨r, ?_⟩
  refine h.mono _ _ (h.meet _ _ hx.2.2 hy.2.2) ?_
  rintro w ⟨a,b⟩
  have agree (t : Nat) (ht : t < p.nSeason*p.nPeriod) :
      x.quoted w t = y.quoted w t ∧ (x.sold w t ↔ y.sold w t) ∧ x.stock w t = y.stock w t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      have pr (i : Nat) (hi : i < t) := ih i hi (lt_trans hi ht)
      have p1 : (fun i => if i < t then x.quoted w i else 0) =
          (fun i => if i < t then y.quoted w i else 0) := by
        funext i; split
        · next hi => exact (pr i hi).1
        · rfl
      have p2 : (fun i => i < t ∧ x.sold w i) = (fun i => i < t ∧ y.sold w i) := by
        funext i; apply propext; by_cases hi : i < t
        · simp only [hi,true_and,(pr i hi).2.1]
        · simp [hi]
      have q : x.quoted w t = y.quoted w t := by rw [hx.2.1 w t ht,hy.2.1 w t ht,r,p1,p2]
      have mp : 0 < p.nPeriod := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.mul_zero] at ht; omega)
      let l : Fin p.nSeason := ⟨t/p.nPeriod,(Nat.div_lt_iff_lt_mul mp).mpr ht⟩
      let s : Fin p.nPeriod := ⟨t%p.nPeriod,Nat.mod_lt _ mp⟩
      have e : l.val*p.nPeriod+s.val = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t _
      have st : x.stock w t = y.stock w t := by
        by_cases f : s.val = 0
        · rw [f,Nat.add_zero] at e
          rw [← e,(a l).1,(b l).1]
        · let u : Fin p.nPeriod := ⟨s.val-1,lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩
          have ue : u.val+1 = s.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero f)
          have i : u.val+1 < p.nPeriod := by rw [ue]; exact s.isLt
          have ee : l.val*p.nPeriod+u.val+1=t := by rw [Nat.add_assoc,ue,e]
          have past := pr (l.val*p.nPeriod+u.val) (by omega)
          rw [← ee,((a l).2 u).2 i,((b l).2 u).2 i,past.2.2,past.2.1]
      have u := ((a l).2 s).1
      have v := ((b l).2 s).1
      rw [e] at u v
      exact ⟨q,by rw [u,v,q,st],st⟩
  exact agree

-- This exact observation obligation prevents reuse for a candidate that
-- only reports the rule or erases a trajectory.
theorem report36 (u : GParam) (d : GInput u) (x : (_root_.submitted u).Raw d) :
    (_root_.submitted u).observe d x = x := by rfl

theorem standard36 (a : Data p)
    (ha : (_root_.WholeReference.model p).accepts (read a)) :
    (∀ x v, PlanGraph.Reachable (_root_.WholeReference.model p) (read a) x v →
      ∃ y, PlanGraph.Reachable (_root_.submitted p) (read a) y v ∧ same36 a x y) ∧
    (∀ y v, PlanGraph.Reachable (_root_.submitted p) (read a) y v →
      PlanGraph.Reachable (_root_.WholeReference.model p) (read a) y v) := by
  constructor
  · rintro x v ⟨u, hu, ob, val⟩
    change u = x at ob
    subst x
    let z := Seasonal.build (read a) u.rule
    have f := R15.generated (read a) (laws a) u.rule hu.1
    have ht := noTie a z (actionOf _ ha (laws a) _ f)
    have hs := R15.sound _ ha (laws a) z ht f
    refine ⟨z, ⟨z, f, report36 p _ z, ?_⟩, operator36 a u z hu hs rfl⟩
    exact (R15.price a ha z f).trans ((R15.unique _ (laws a) z u hs hu rfl).trans val)
  · rintro y v ⟨u, hu, ob, val⟩
    rw [report36] at ob
    have ht := noTie a u (actionOf _ ha (laws a) _ hu)
    exact ⟨u, R15.sound _ ha (laws a) u ht hu, ob, (R15.price a ha u hu).symm.trans val⟩
#print axioms R15.report36
