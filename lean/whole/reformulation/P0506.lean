namespace CompleteControl
variable {p : GParam}
abbrev I (p : GParam) := Fin p.nAxis
/-- Continuous versions of the Brownian paths and a complete filtration.
No relation between feasible plans is assumed. -/
structure Laws (d : GInput p) : Prop where
  zero : d.cadlag (fun _ => 0)
  brown : ∀ s i w, d.cadlag (d.brownian s i w)
  mono : ∀ s e f, d.almostSure s e → (∀ w, e w → f w) → d.almostSure s f
  meet : ∀ s e f, d.almostSure s e → d.almostSure s f → d.almostSure s (fun w => e w ∧ f w)
  allFin : ∀ s (e : I p → p.Omega → Prop), (∀ i, d.almostSure s (e i)) →
    d.almostSure s (fun w => ∀ i, e i w)
  complete : ∀ s f g, d.adapted s f → d.almostSure s (fun w => f w = g w) → d.adapted s g
  mean : ∀ s f g, d.almostSure s (fun w => f w = g w) → d.expect s f = d.expect s g
  support : ∀ f g, (∀ t, 0 ≤ t → f t = g t) → d.integral f = d.integral g

def regular (d : GInput p) (x : GPlan p) (w : p.Omega) : Prop :=
  ∀ i, d.cadlag (x.control i w) ∧ d.cadlag (fun t =>
    d.brownian x.space i w t + ∑ j, d.matrix i j * x.control j w t)
def canon (d : GInput p) (x : GPlan p) : GPlan p :=
  ⟨x.space,fun i w => if regular d x w then x.control i w else (fun _ => 0)⟩
def output (p : GParam) := {submitted p with observe := fun d x => canon (p:=p) d ((submitted p).observe d x)}

theorem fixed {d : GInput p} {x : GPlan p} (hx : (gold p).feasible d x) :
    canon d x = x := by
  have ex : (fun i w => if regular d x w then x.control i w else (fun _ => 0)) = x.control :=
    funext (fun _ => funext (fun w => if_pos (show regular d x w from fun i => hx.2.1 i w)))
  unfold canon
  rw [ex]

theorem forward (d : GInput p) (hd : (gold p).accepts d) (L : Laws d) (x : GPlan p)
    (hx : (gold p).feasible d x) : (submitted p).feasible d x := by
  refine ⟨fun i => ⟨(hx.1 i).1,(hd.2.2.2 x.space i).1,(hx.1 i).2⟩,?_⟩
  have hz := L.allFin x.space (fun i w => d.brownian x.space i w 0 = 0)
    (fun i => (hd.2.2.2 _ i).2)
  refine L.mono _ _ _ (L.meet _ _ _ hx.2.2 hz) ?_
  rintro w ⟨h,z⟩ i
  refine ⟨⟨(hx.2.1 i w).1,(hx.2.1 i w).2, L.brown _ _ _⟩,
    ⟨z i,(h i).1,?_,((h i).2 0 le_rfl).1⟩,(h i).2⟩
  rw [z i,zero_add]

theorem backward (d : GInput p) (L : Laws d) (x : GPlan p)
    (hx : (submitted p).feasible d x) : (gold p).feasible d (canon d x) := by
  have good : d.almostSure x.space (regular d x) :=
    L.mono _ _ _ hx.2 (fun w hw i => ⟨(hw i).1.1,(hw i).1.2.1⟩)
  simp only [gold,WholeReference.model,canon]
  refine ⟨fun i => ⟨L.complete _ _ _ (hx.1 i).1 ?_,L.complete _ _ _ (hx.1 i).2.2 ?_⟩,?_,?_⟩
  · refine L.mono _ _ _ good ?_
    intro w hw
    simp only [if_pos hw]
  · refine L.mono _ _ _ good ?_
    intro w hw
    simp only [if_pos hw]
  · intro i w
    by_cases h : regular d x w
    · simp only [if_pos h];exact h i
    · simp only [if_neg h,mul_zero,Finset.sum_const_zero,add_zero]
      exact ⟨L.zero,L.brown _ _ _⟩
  · refine L.mono _ _ _ (L.meet _ _ _ hx.2 good) ?_
    rintro w ⟨h,g⟩ i
    simp only [if_pos g]
    exact ⟨(h i).2.1.2.1,(h i).2.2⟩

theorem value (d : GInput p) (L : Laws d) (x : GPlan p)
    (hx : (submitted p).feasible d x) : (gold p).value d (canon d x) = (submitted p).value d x := by
  simp only [gold,WholeReference.model,submitted,canon,neg_mul]
  apply L.mean
  refine L.mono _ _ _ hx.2 ?_
  intro w hw
  have g : regular d x w := fun i => ⟨(hw i).1.1,(hw i).1.2.1⟩
  apply L.support
  intro t ht
  simp only [if_pos g,if_pos ht]
end CompleteControl

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ CompleteControl.Laws d}
    (CompleteControl.output p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x hx
    have eq := CompleteControl.fixed (d:=d) (x:=x) hx
    have hy := CompleteControl.forward d h.1 h.2 x hx
    have hv := CompleteControl.value d h.2 x hy
    rw [eq] at hv
    exact ⟨x,hy,eq,hv.symm⟩
  · exact fun d h x hx => ⟨CompleteControl.canon (p:=p) d x,CompleteControl.backward d h.2 x hx,
      rfl,CompleteControl.value d h.2 x hx⟩
end
#print axioms effective
