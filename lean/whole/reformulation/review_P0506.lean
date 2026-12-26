namespace RegularVersion
variable {p : GParam}
abbrev I (p : GParam) := Fin p.nAxis

/-- A completion can live on a different filtered space, chosen by the
    controller. The original filtration need not contain any null sets.
    The four fields apply to probability, processes and expectations,
    independently of the control equations and the objective. -/
structure Completion (d : GInput p) (s t : p.Space) : Prop where
  same : ∀ e, d.almostSure s e → d.almostSure t e
  paths : ∀ i w, d.cadlag (d.brownian t i w)
  version : d.almostSure s (fun w => ∀ i, d.brownian t i w = d.brownian s i w)
  adapt : ∀ f g, d.adapted s f → d.almostSure s (fun w => f w = g w) → d.adapted t g
  mean : ∀ f g, d.almostSure s (fun w => f w = g w) → d.expect s f = d.expect t g

structure Laws (d : GInput p) : Prop where
  zero : d.cadlag (fun _ => 0)
  mono : ∀ s e f, d.almostSure s e → (∀ w, e w → f w) → d.almostSure s f
  meet : ∀ s e f, d.almostSure s e → d.almostSure s f → d.almostSure s (fun w => e w ∧ f w)
  allFin : ∀ s (e : I p → p.Omega → Prop), (∀ i, d.almostSure s (e i)) →
    d.almostSure s (fun w => ∀ i, e i w)
  available : ∀ s, ∃ t, Completion d s t
  support : ∀ f g, (∀ t, 0 ≤ t → f t = g t) → d.integral f = d.integral g

def regular (d : GInput p) (x : GPlan p) (w : p.Omega) : Prop :=
  ∀ i, d.cadlag (x.control i w) ∧ d.cadlag (fun t =>
    d.brownian x.space i w t + ∑ j, d.matrix i j * x.control j w t)
def good (d : GInput p) (x : GPlan p) (s : p.Space) (w : p.Omega) : Prop :=
  regular d x w ∧ ∀ i, d.brownian s i w = d.brownian x.space i w
def lift (d : GInput p) (x : GPlan p) (s : p.Space) : GPlan p :=
  ⟨s,fun i w => if good d x s w then x.control i w else (fun _ => 0)⟩
def canon (d : GInput p) (x : GPlan p) : GPlan p :=
  if ∀ w, regular d x w then x
  else if h : ∃ t, Completion d x.space t then lift d x (Classical.choose h) else x
def output (p : GParam) := {submitted p with observe := fun d x => canon (p:=p) d ((submitted p).observe d x)}

theorem fixed {d : GInput p} {x : GPlan p} (hx : (gold p).feasible d x) : canon d x = x :=
  if_pos (show ∀ w, regular d x w from fun w i => hx.2.1 i w)

theorem forward (d : GInput p) (hd : (gold p).accepts d) (L : Laws d) (x : GPlan p)
    (hx : (gold p).feasible d x) : (submitted p).feasible d x := by
  refine ⟨fun i => ⟨(hx.1 i).1,(hd.2.2.2 x.space i).1,(hx.1 i).2⟩,?_⟩
  have hz := L.allFin x.space (fun i w => d.brownian x.space i w 0 = 0)
    (fun i => (hd.2.2.2 _ i).2)
  obtain ⟨s,c⟩ := L.available x.space
  refine L.mono _ _ _ (L.meet _ _ _ hx.2.2 (L.meet _ _ _ hz c.version)) ?_
  rintro w ⟨h,z,v⟩ i
  refine ⟨⟨(hx.2.1 i w).1,(hx.2.1 i w).2, ?_⟩,
    ⟨z i,(h i).1,?_,((h i).2 0 le_rfl).1⟩,(h i).2⟩
  · rw [← v i]
    exact c.paths _ _
  · rw [z i,zero_add]

theorem plainValue (d : GInput p) (L : Laws d) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold,WholeReference.model,submitted,neg_mul]
  apply congrArg (d.expect x.space)
  funext w
  apply L.support
  intro t ht
  simp only [if_pos ht]

theorem transfer (d : GInput p) (L : Laws d) (x : GPlan p)
    (hx : (submitted p).feasible d x) (s : p.Space) (c : Completion d x.space s) :
    (gold p).feasible d (lift d x s) ∧
    (gold p).value d (lift d x s) = (submitted p).value d x := by
  have event : d.almostSure x.space (good d x s) :=
    L.mono _ _ _ (L.meet _ _ _ hx.2 c.version)
      (fun w hw => ⟨fun i => ⟨(hw.1 i).1.1,(hw.1 i).1.2.1⟩, hw.2⟩)
  constructor
  · simp only [gold,WholeReference.model,lift]
    refine ⟨fun i => ⟨c.adapt _ _ (hx.1 i).1 ?_,c.adapt _ _ (hx.1 i).2.2 ?_⟩,?_,?_⟩
    · refine L.mono _ _ _ event ?_
      intro w hw
      simp only [if_pos hw]
    · refine L.mono _ _ _ event ?_
      intro w hw
      simp only [if_pos hw,hw.2]
    · intro i w
      by_cases h : good d x s w
      · simp only [if_pos h,h.2]; exact h.1 i
      · simp only [if_neg h,mul_zero,Finset.sum_const_zero,add_zero]
        exact ⟨L.zero,c.paths _ _⟩
    · refine c.same _ (L.mono _ _ _ (L.meet _ _ _ hx.2 event) ?_)
      rintro w ⟨h,g⟩ i
      simp only [if_pos g,g.2]
      exact ⟨(h i).2.1.2.1,(h i).2.2⟩
  · rw [← plainValue d L x]
    simp only [gold,WholeReference.model,lift]
    symm
    apply c.mean
    refine L.mono _ _ _ event ?_
    intro w hw
    simp only [if_pos hw, hw.2]

theorem reverse (d : GInput p) (L : Laws d) (x : GPlan p)
    (hx : (submitted p).feasible d x) :
    (gold p).feasible d (canon d x) ∧
    (gold p).value d (canon d x) = (submitted p).value d x := by
  unfold canon
  by_cases h : ∀ w, regular d x w
  · rw [if_pos h]
    exact ⟨⟨fun i => ⟨(hx.1 i).1,(hx.1 i).2.2⟩,fun i w => h w i,
      L.mono _ _ _ hx.2 (fun w hw i => ⟨(hw i).2.1.2.1,(hw i).2.2⟩)⟩, plainValue d L x⟩
  · rw [if_neg h,dif_pos (L.available x.space)]
    exact transfer d L x hx _ (Classical.choose_spec (L.available x.space))
end RegularVersion

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ RegularVersion.Laws d}
    (RegularVersion.output p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x hx
    exact ⟨x,RegularVersion.forward d h.1 h.2 x hx,RegularVersion.fixed hx,
      (RegularVersion.plainValue d h.2 x).symm⟩
  · intro d h x hx
    have r := RegularVersion.reverse d h.2 x hx
    exact ⟨RegularVersion.canon d x,r.1,rfl,r.2⟩
end
#print axioms effective
