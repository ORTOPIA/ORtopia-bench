-- The public neighbor budget can exceed the number of other agents.
-- Prove feasibility by propagating the empty state through the real tick.
def dry (s : State p) : Prop := s.traffic = [] ∧ (∀ e,s.queue e = []) ∧
    (∀ e,s.outside e = []) ∧ s.created = 0 ∧ s.finished = 0

theorem foldDry {α : Type} (f : State p → α → State p)
    (h : ∀ s i, dry s → dry (f s i)) (xs : List α) (s : State p) (hs : dry s) :
    dry (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons a xs ih => exact ih _ (h s a hs)

theorem noRelease (s : State p) (t : ℕ) (v : V) (hs : dry s) : dry (discharge d t s v) := by
  unfold discharge
  dsimp only
  split
  · exact hs
  · refine foldDry _ ?_ _ _ hs
    intro a e ha
    split
    · refine foldDry _ ?_ _ _ ha
      intro b _ hb
      simpa only [release,hb.2.1 e] using hb
    · exact ha

theorem noAdmission (s : State p) (t : ℕ) (r : R) (h : dry s) : dry (admit d t s r) := by
  refine ⟨?_,h.2.1,?_,h.2.2.2⟩
  · simp [admit,h.1,h.2.2.1]
  · intro i
    by_cases eq : i = r
    · subst i; simp [admit,h.2.2.1]
    · simp [admit,Function.update_noteq eq,h.2.2.1]

def keep : Policy p := fun _ _ _ _ => true

theorem dryStep (e : E) (s : State p) (t : Fin p.seconds) (hs : dry s) :
    dry (tick d keep e s t) := by
  let a := if t.val % d.controlInterval = 0 then choose d s keep e t else s
  have ha : dry a := by dsimp only [a];split <;> exact hs
  let b := (List.finRange p.roads).foldl (admit d t.val) a
  have hb : dry b := foldDry _ (fun z r => noAdmission z t.val r) _ _ ha
  let c := finishTravel t.val b
  have hc : dry c := by
    dsimp only [c,finishTravel]
    simp only [hb.1,List.filter_nil,List.foldl_nil]
    exact ⟨rfl,hb.2⟩
  let g := {c with lights := updateLight d c t.val}
  have hg : dry g := hc
  let op := fun (y : State p) (j : V) => discharge d t.val y
    ⟨(t.val+j.val)%p.nodes,Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  have live : dry ((List.finRange p.nodes).foldl op g) :=
    foldDry op (fun y j => noRelease y t.val _) _ _ hg
  unfold tick
  dsimp only
  split <;> exact live

theorem good : (WholeReference.model p).feasible d keep := by
  intro e n _
  have empty : dry (init p) := ⟨rfl,fun _ => rfl,fun _ => rfl,rfl,rfl⟩
  have hs := foldDry (tick d keep e) (dryStep e) ((List.finRange p.seconds).take n) _ empty
  simp [invariant,occupied,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2]

theorem noNeighbor (x : (submitted p).Raw d) (hx : (submitted p).feasible d x) : False := by
  have info := hx.2.2.2.2.1 0 0 0
  have length := info.1
  let i : Fin (x.2.2.2.2.2.2.1 0 0 0).length := ⟨1, by rw [length];decide⟩
  have other := info.2 i
  rw [if_neg (by decide : (1:ℕ) ≠ 0)] at other
  obtain ⟨a,ha,_⟩ := other
  exact ha (Fin.eq_zero a)
end Traffic
open Traffic

theorem threshold31 :
    (WholeReference.model p).accepts d ∧
    (∃ x, (WholeReference.model p).feasible d x) ∧
    ¬ (∃ y, (submitted p).feasible d y) :=
  ⟨legal,⟨keep,good⟩,fun ⟨y,hy⟩ => noNeighbor y hy⟩

theorem graph31 : ¬ (∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q)) := by
  intro h
  apply PlanGraph.refOnly (a := WholeReference.model p) (b := submitted p) d keep legal good _ (h p)
  exact fun ⟨y,hy,_,_⟩ => noNeighbor y hy
end

