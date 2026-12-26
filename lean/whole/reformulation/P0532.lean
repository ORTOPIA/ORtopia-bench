namespace SquareLaw
abbrev UnitCoord := { x : ℝ // 0 ≤ x ∧ x ≤ 1 }
abbrev Event := ℝ → ℝ → Prop
def clip (e : Event) : Event := fun x y => (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1) ∧ e x y

/-- The public primitive represents a probability law on the unit square.
The assumptions refer only to the sample space and its total mass. -/
def Represents {p : GParam} (d : GInput p) : Prop :=
  ∀ m, d.borelProbabilitySquare m →
    ∃ μ : (UnitCoord → UnitCoord → Prop) → ℝ,
      μ (fun _ _ => True) = 1 ∧ ∀ e : Event, m e = μ (fun x y => e x.val y.val)

theorem laws {p : GParam} {d : GInput p} (h : Represents d) (m : Event → ℝ)
    (hm : d.borelProbabilitySquare m) :
    m (fun x y => (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1)) = 1 ∧
      ∀ e : Event, m (clip e) = m e := by
  obtain ⟨μ,ht,hμ⟩ := h m hm
  constructor
  · rw [hμ]
    apply Eq.trans _ ht
    congr 1
    funext x y
    exact propext ⟨fun _ => trivial, fun _ => ⟨x.property, y.property⟩⟩
  · intro e
    rw [hμ,hμ]
    congr 1
    funext x y
    exact propext ⟨fun h' => h'.2.2, fun h' => ⟨x.property,y.property,h'⟩⟩

theorem feasible {p : GParam} (d : GInput p) (hd : Represents d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨sq,_,marg⟩
    have h := (laws hd x.mass sq).2
    refine ⟨sq,fun e he => ⟨?_,?_⟩⟩
    · exact (h (fun a _ => e a)).symm.trans (marg e he).1
    · exact (h (fun _ b => e b)).symm.trans (marg e he).2
  · rintro ⟨sq,marg⟩
    obtain ⟨norm,h⟩ := laws hd x.mass sq
    refine ⟨sq,norm,fun e he => ⟨?_,?_⟩⟩
    · exact (h (fun a _ => e a)).trans (marg e he).1
    · exact (h (fun _ b => e b)).trans (marg e he).2

theorem value {p : GParam} (d : GInput p) (hd : Represents d) (x : GPlan p)
    (hx : (gold p).feasible d x) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold,WholeReference.model,submitted]
  apply congrArg (d.integral 0 2)
  funext t
  have h := (laws hd x.mass hx.1).2 (fun a b => a + b > t)
  unfold clip at h
  rw [h]
  <;> rfl
end SquareLaw

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ SquareLaw.Represents d} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x hx
    exact ⟨x, (SquareLaw.feasible d h.2 x).mp hx, rfl, (SquareLaw.value d h.2 x hx).symm⟩
  · intro d h x hx
    have ref := (SquareLaw.feasible d h.2 x).mpr hx
    exact ⟨x,ref,rfl,SquareLaw.value d h.2 x ref⟩
end
#print axioms effective
