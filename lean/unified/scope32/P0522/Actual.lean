import Full
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
noncomputable section
namespace Full522
open RegretAudit RegretAudit.Stock WholeReference Set MeasureTheory
variable {p : Parameter} (d : Input p) [inst : MeasurableSpace p.Omega]
variable (P : p.Curve → @Measure p.Omega inst)
def faithfulOps :=
  (∀ q, d.cadlag d.horizon q → d.measurable d.horizon q) ∧
  (∀ c f, d.almostSure f ↔ ∀ᵐ w ∂P c, f w) ∧
  ∀ t (f : ℝ → ℝ), d.integral t f = ∫ s in Ioc 0 t, f s

theorem manuscriptRows (hd : (model p).accepts d) (hh : faithfulOps d P)
    (x : Plan p) (hx : x ∈ common d) (r : ℝ) :
    (submitted p).feasible d (x,r) ↔
    x ∈ proposed d P ∧ within d x ∧ checked d x r := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨c0,_⟩,_,_,_,_,_,_,hb⟩ := hd
  obtain ⟨hm,ha,hi⟩ := hh
  constructor
  · intro h
    refine ⟨⟨hx,(exactHistory26 d x).mp ?_,?_,?_⟩,?_,?_⟩
    · intro t ht c w j z he
      apply (h.1 c w).2.2 j z t
      refine ⟨ht,?_⟩
      intro s hs
      have q := congrFun he ⟨s,hs⟩
      exact ⟨by simpa only [observe26,sales,intensity,ne_eq,ite_not,hi] using
        congrArg Prod.snd q, congrArg Prod.fst q⟩
    · exact fun c w => (h.1 c w).1.2
    · intro c
      have e := (ha c _).mp (h.2.1 c)
      simpa only [sales,intensity,ne_eq,ite_not,hi] using e
    · intro c
      refine ⟨(hb c).1,?_⟩
      simpa only [revenue,ne_eq,ite_not] using (h.2.2.2.2 c).1
    · refine ⟨(h.2.2.2.2 c0).2.1.1,(h.2.2.2.2 c0).2.1.2,?_⟩
      intro c
      simpa only [revenue,ne_eq,ite_not] using (h.2.2.2.2 c).2.2
  · rintro ⟨⟨_,hp,hq,hr⟩,hw,h0,h1,hu⟩
    refine ⟨?_,?_,?_,fun c => (hb c).1,?_⟩
    · intro c w
      refine ⟨⟨hm _ (hx.1 c w),hq c w⟩,hx.1 c w,?_⟩
      rintro j z t ⟨ht,e⟩
      apply (exactHistory26 d x).mpr hp t ht c w j z
      funext s
      have g := e s.val s.property
      exact Prod.ext g.2 (by simpa only [observe26,sales,intensity,ne_eq,ite_not,hi] using g.1)
    · intro c
      apply (ha c _).mpr
      simpa only [sales,intensity,ne_eq,ite_not,hi] using hr c
    · intro c
      rw [(hb c).2]
      apply congrArg sSup
      apply congrArg Set.range
      funext q
      split_ifs with u v v
      · simp only [ne_eq,ite_not]
      · apply False.elim
        apply v
        refine ⟨⟨u.1,fun t ht => Or.symm (u.2.1 t ht)⟩,?_⟩
        simpa only [ne_eq,ite_not] using u.2.2
      · apply False.elim
        apply u
        refine ⟨v.1.1,fun t ht => Or.symm (v.1.2 t ht),?_⟩
        simpa only [ne_eq,ite_not] using v.2
      · rfl
    · intro c
      refine ⟨?_,⟨h0,h1⟩,?_⟩
      · simpa only [revenue,ne_eq,ite_not] using (hw c).2
      · simpa only [revenue,ne_eq,ite_not] using hu c

-- Actual submitted rows with the common historical measurability required
-- by the two source texts, without imposing the R20 demand-only rule.
def values := {r | ∃ x ∈ common d, (submitted p).feasible d (x,r)}
theorem actual (hd : (model p).accepts d) (hh : faithfulOps d P) (hs : paperBounds d P) :
    lowerBounds (admissibleValues d (policies d P)) = lowerBounds (values d) ∧
    ∀ x, (x ∈ policies d P ∧
        IsLeast (admissibleValues d (policies d P)) (paperWorst d x)) ↔
      (x ∈ common d ∧ ∃ r, (submitted p).feasible d (x,r) ∧ IsLeast (values d) r) := by
  obtain ⟨hp,⟨c⟩,pos⟩ := primitiveOfInput d P hd
  let B := {x | x ∈ proposed d P ∧ within d x}
  have e : values d = submittedValues d B := by
    ext r
    constructor
    · rintro ⟨x,hx,hr⟩
      obtain ⟨h1,h2,h3⟩ := (manuscriptRows d P hd hh x hx r).mp hr
      exact ⟨x,⟨h1,h2⟩,h3⟩
    · rintro ⟨x,⟨h1,h2⟩,h3⟩
      exact ⟨x,h1.1,(manuscriptRows d P hd hh x h1.1 r).mpr ⟨h1,h2,h3⟩⟩
  rw [e]
  have h := exact d P hp c pos hs
  refine ⟨h.2.1,?_⟩
  intro x
  rw [h.2.2 x]
  constructor
  · rintro ⟨⟨h1,h2⟩,r,h3,h4⟩
    exact ⟨h1.1,r,(manuscriptRows d P hd hh x h1.1 r).mpr ⟨h1,h2,h3⟩,h4⟩
  · rintro ⟨hx,r,hr,h4⟩
    obtain ⟨h1,h2,h3⟩ := (manuscriptRows d P hd hh x hx r).mp hr
    exact ⟨⟨h1,h2⟩,r,h3,h4⟩

end Full522
end
#print axioms Full522.manuscriptRows
#print axioms Full522.actual
