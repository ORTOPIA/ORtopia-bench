open scoped BigOperators
namespace Repairman
variable {p : GParam}
structure Laws (d : GInput p) : Prop where
  mono : ∀ a b, d.almostSure a → (∀ w, a w → b w) → d.almostSure b
  meet : ∀ a b, d.almostSure a → d.almostSure b → d.almostSure (fun w => a w ∧ b w)
  unions : ∀ t (a : Nat → p.World → Prop), (∀ i, d.visibleEvent t (a i)) →
    d.visibleEvent t (fun w => ∃ i, a i w)
  complete : ∀ t a b, d.visibleEvent t a → d.almostSure (fun w => a w ↔ b w) → d.visibleEvent t b

def road (d : GInput p) (x : GPlan p) (w : p.World) (k : Nat) :=
  let a := x.startService w (x.order w k) + d.duration w (x.order w k)
  let b := x.startService w (x.order w k.succ)
  let t := fun (n i : Nat) => a + (b-a) * ((i : ℝ) / (n.succ : ℝ))
  let dx := fun n (i : Nat) => x.locX w (t n i) - x.locX w (t n i.succ)
  let dy := fun n (i : Nat) => x.locY w (t n i) - x.locY w (t n i.succ)
  sSup (Set.range fun n : Nat => ∑ i : Fin n.succ,
      Real.sqrt (dx n i.val * dx n i.val + dy n i.val * dy n i.val))

/-- The problem additionally assumes that mean driving time converges.
Taking all equal-mesh polygon lengths records distance actually travelled,
including detours. The length of a wait alone is zero. -/
def travel (d : GInput p) (x : GPlan p) :=
  d.converges (fun j => d.expect (fun w => sSup (Set.range (fun k : Nat =>
    if x.order w k.succ = j then road d x w k else 0))))

theorem metric (a b c e t s : ℝ) (le : s ≤ t) :
    Real.sqrt ((a-b)*(a-b)+(c-e)*(c-e)) ≤ t-s ↔
      (b-a)^2 + (e-c)^2 ≤ (t-s)^2 := by
  rw [Real.sqrt_le_iff]
  have z := sub_nonneg.mpr le
  have id : (a-b)*(a-b)+(c-e)*(c-e) = (b-a)^2 + (e-c)^2 := by ring
  simp only [id,z,true_and]

theorem feas (d : GInput p) (h : Laws d) (x : GPlan p) :
    ((gold p).feasible d x ∧ travel d x) ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨⟨speed,order,vis,jobs,path,cost⟩,drive⟩
    refine ⟨?_,?_,?_,?_,drive,cost⟩
    · intro t ht
      refine ⟨(vis t ht).1,(vis t ht).2.1,?_⟩
      intro i j
      simpa only [and_comm] using (vis t ht).2.2.2 i j
    · refine h.mono _ _ (h.meet _ _ speed path) ?_
      rintro w ⟨sp,pa⟩
      exact ⟨sp,fun t ht => ⟨(pa t ht).1,fun s hs =>
        (metric _ _ _ _ _ _ hs).mpr ((pa t ht).2 s hs)⟩⟩
    · refine h.mono _ _ (h.meet _ _ order jobs) ?_
      rintro w ⟨⟨sur,inj⟩,⟨a,b⟩⟩
      exact ⟨sur,inj,fun i => (a i).1,b⟩
    · exact h.mono _ _ jobs (fun _ hw j => (hw.1 j).2)
  · rintro ⟨vis,path,order,jobs,drive,cost⟩
    refine ⟨⟨h.mono _ _ path (fun _ hw => hw.1),
      h.mono _ _ order (fun _ hw => ⟨hw.1,hw.2.1⟩),?_,?_,?_,cost⟩,drive⟩
    · intro t ht
      obtain ⟨vx,vy,v⟩ := vis t ht
      refine ⟨vx,vy,?_,?_⟩
      · intro j
        apply h.complete t _ _ (h.unions t
          (fun i w => x.order w i = j ∧ x.startService w j ≤ t) (fun i => v i j))
        refine h.mono _ _ order ?_
        intro w hw
        obtain ⟨i,hi⟩ := hw.1 j
        exact ⟨fun ⟨_,_,e⟩ => e,fun e => ⟨i,hi,e⟩⟩
      · intro i j
        simpa only [and_comm] using v i j
    · refine h.mono _ _ (h.meet _ _ order jobs) ?_
      rintro w ⟨ord,jo⟩
      exact ⟨fun i => ⟨ord.2.2.1 i,jo i⟩,ord.2.2.2⟩
    · refine h.mono _ _ path ?_
      intro w hw t ht
      exact ⟨(hw.2 t ht).1,fun s hs =>
        (metric _ _ _ _ _ _ hs).mp ((hw.2 t ht).2 s hs)⟩
end Repairman

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ Repairman.Laws d
                 feasible := fun d x => (gold p).feasible d x ∧ Repairman.travel d x}
    (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x,(Repairman.feas d h.2 x).mp hx,rfl,rfl⟩
  · exact fun d h x hx => ⟨x,(Repairman.feas d h.2 x).mpr hx,rfl,rfl⟩
end
#print axioms effective
