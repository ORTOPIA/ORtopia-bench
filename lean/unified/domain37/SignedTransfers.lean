-- Signed continuation values. Reuse only the general cost and recursion
-- lemmas, with neither the old sign condition nor a restricted input domain.
theorem forward (d : GInput p) (x : GPlan p) (q : N p → ℝ)
    (hx : (gold p).feasible d x)
    (eq : ∀ i, q i = cost d x i + nextCost d q i) :
    (submitted p).feasible d (x,q) := by
  obtain ⟨cover,store,ship,cap,step⟩ := hx
  refine ⟨⟨fun n j => (store n j).2.2.2,ship,fun n i => (cover n i).2⟩,?_,?_,?_,
          fun n j => (store n j).2.1,fun n i => (cover n i).1,?_,?_,eq⟩
  · intro n j hn
    obtain ⟨a,_,b,_⟩ := store n j
    rw [hn] at a b
    exact ⟨a.trans (by simp [Option.elim]; ring),b⟩
  · intro a n j hn
    have z := (store n j).1
    rw [hn] at z
    exact z.trans (by simp [Option.elim]; ring)
  · intro a n j hn
    have z := (store n j).2.2.1
    rw [hn] at z
    exact z.trans (congrArg (x.capacity a j + ·) (expEq d x a j).symm)
  · exact fun n => (sameOne (x.activated n)).mpr (cap n)
  · exact fun a n l hn => (sameBit _ _).mpr (step n a l hn)

theorem reverse (d : GInput p) (x : GPlan p) (q : N p → ℝ)
    (hy : (submitted p).feasible d (x,q)) :
    (gold p).feasible d x ∧ (∀ i, q i = cost d x i + nextCost d q i) := by
  obtain ⟨⟨nn,ship,short⟩,root,carry,expand,lim,cover,cap,persist,eq⟩ := hy
  refine ⟨⟨fun n i => ⟨cover n i,short n i⟩,?_,ship,?_,?_⟩,eq⟩
  · intro n j
    refine ⟨?_,lim n j,?_,nn n j⟩
    · cases e : d.parent n with
      | none => exact (root n j e).1.trans (by simp [Option.elim]; ring)
      | some a => exact (carry a n j e).trans (by simp [Option.elim]; ring)
    · cases e : d.parent n with
      | none => exact (root n j e).2
      | some a => exact (expand a n j e).trans (congrArg (x.capacity a j + ·) (expEq d x a j))
  · exact fun n => (sameOne (x.activated n)).mp (cap n)
  · exact fun n a l e => (sameBit _ _).mp (persist a n l e)
end Rescue

open Rescue

theorem signedContinuation37 :
    ∀ p : WholeReference.Parameter,
      PlanGraph.Equivalent (WholeReference.model p) (_root_.submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    let q := total d x (p.descendants+1)
    have eq := fun i => recurs d hd x (p.descendants+1) i (by omega)
    exact ⟨(x,q),Rescue.forward d x q hx eq,rfl,(costEq d hd x q eq).symm⟩
  · rintro d hd ⟨x,q⟩ hy
    obtain ⟨hx,eq⟩ := Rescue.reverse d x q hy
    exact ⟨x,hx,rfl,costEq d hd x q eq⟩
end
#print axioms Rescue.forward
#print axioms Rescue.reverse
#print axioms signedContinuation37
