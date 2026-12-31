"""Prove that support restrictions commute with endpoint counting.

The reference domain orders boarding and alighting stops. A positive
quantity is allowed only on a compatible path. Hence the submitted
indicator can be removed for each feasible plan, including in its cost.
The sum of the two endpoint contributions is checked separately.
"""


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin",)


def applicable(reference, compiled):
    return (compiled.get("observe") == "x"
            and all(token in reference for token in
                    ("def legal ", "def feasible ", "private def bit ", "stationCapacity", "fleetOf"))
            and all(token in compiled.get("feasible", "") for token in
                    (".units", ".position", ".board", ".alight", ".origin", ".destination")))


def source(reference, compiled):
    return _SOURCE


_SOURCE = """open WholeReference
open private bit from WholeReference

private def covered {p : GParam} (d : GInput p) (x : GPlan p) : Prop :=
  ∀ k l s t, 0 < x.units k l s t → d.board l s = true ∧ d.origin k s = true ∧
    d.alight l t = true ∧ d.destination k t = true

private theorem restoreUnit {p : GParam} {d : GInput p} {x : GPlan p}
    (legal : (gold p).accepts d) (h : covered d x) (k : Fin p.goods) (l : Fin p.lines)
    (s t : Fin p.stops) :
    (if d.board l s = true ∧ d.origin k s = true ∧ d.alight l t = true ∧
      d.destination k t = true ∧ d.position l s < d.position l t then x.units k l s t else 0)
        = x.units k l s t := by
  rcases Nat.eq_zero_or_pos (x.units k l s t) with e|e
  · simp [e]
  obtain ⟨a,b,c,f⟩ := h k l s t e
  exact if_pos ⟨a,b,c,f,legal.2.2.2.2 l s t a c⟩

private theorem swapExists {α : Type} (f g : α → Prop) :
    (∃ i, f i ∧ g i) ↔ ∃ i, g i ∧ f i := by simp only [and_comm]

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1400000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : GPlan p), (gold p).accepts d →
          ((gold p).feasible d x ↔ (submitted p).feasible d x))
        (same : ∀ d (x : GPlan p), (gold p).accepts d → (gold p).feasible d x →
          (gold p).value d x = (submitted p).value d x) => ?_) ?rows ?cost
    case cost =>
      intro d x hd hx
      dsimp only [gold,WholeReference.model,submitted]
      simp only [restoreUnit hd (show covered d x from hx.1)]
    case rows =>
      intro d x hd
      dsimp only [gold, WholeReference.model, submitted, feasible, bit]
      simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_add_distrib,add_assoc,gt_iff_lt]
      constructor
      · rintro ⟨ok,b,g,l,f,a,s,c,v,u,k,r⟩
        simp only [restoreUnit hd (show covered d x from ok)]
        refine ⟨?_,b,g,l,f,a,?_,?_,v,u,k,r⟩
        · intro i j m n e
          obtain ⟨o,p,q,w⟩ := ok i j m n e
          exact ⟨o,p,q,w,hd.2.2.2.2 j m n o q⟩
        · intro i h
          exact (swapExists _ _).mp (s i h)
        · intro i h
          exact ⟨(swapExists _ _).mp (c i h).1,(swapExists _ _).mp (c i h).2⟩
      · rintro ⟨ok,b,g,l,f,a,s,c,v,u,k,r⟩
        have mask : covered d x := by
          intro i j m n e
          obtain ⟨o,p,q,w,_⟩ := ok i j m n e
          exact ⟨o,p,q,w⟩
        simp only [restoreUnit hd mask] at u k r
        refine ⟨mask,b,g,l,f,a,?_,?_,v,u,k,r⟩
        · intro i h
          exact (swapExists _ _).mp (s i h)
        · intro i h
          exact ⟨(swapExists _ _).mp (c i h).1,(swapExists _ _).mp (c i h).2⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d hd x hx => ⟨x,(rows d x hd).mp hx,rfl,(same d x hd hx).symm⟩
    · intro d hd x hx
      have hr := (rows d x hd).mpr hx
      exact ⟨x,hr,rfl,same d x hd hr⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
