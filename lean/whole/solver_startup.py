"""Transfer initial and predecessor rows with a free epigraph variable.

Split the initial state from the previous period. Order the endpoints
before rewriting differences of natural numbers in the look-back masks.
Preserve every admissible fee, without assuming that it is minimal.
"""


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin",)


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "(Prod.fst x)"
            and all(t in reference for t in ("private def before", "private def bit",
                    "structure Decision", "x.toPlan", "x.fee", "def feasible"))
            and all(t in rows for t in ("Prod.snd", ".initialPower", ".startupCost",
                                        ".minUp", ".minDown", ".shutdownRamp")))


def source(reference, compiled):
    return _SOURCE


_SOURCE = """open WholeReference
open private bit before from WholeReference

private theorem early {p : GParam} {α : Type} (z : α) (f : Period p → α) (t : Period p)
    (e : t.val = 0) : before z f t = z := by
  rcases t with ⟨_ | n,h⟩
  · rfl
  · simp at e

private theorem prev {p : GParam} {α : Type} (z : α) (f : Period p → α) (t u : Period p)
    (e : t.val = u.val+1) : before z f t = f u := by
  rcases u with ⟨n,h⟩
  rcases t with ⟨_ | m,k⟩
  · simp at e
  · have eq : m = n := Nat.succ.inj e
    subst m
    rfl

private theorem win (a b c : Nat) :
    (a ≤ b ∧ b-a < c) ↔ (a ≤ b ∧ b < a+c) := by omega
private theorem spanWin (a b c : Nat) :
    (a < b ∧ b-a ≤ c) ↔ (a < b ∧ b ≤ a+c) := by omega

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1600000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : Decision p), (gold p).feasible d x ↔
      (submitted p).feasible d (x.toPlan,x.fee)) => ?_) ?rows
    case rows =>
      intro d x
      dsimp only [gold,WholeReference.model,feasible,submitted]
      simp only [win,spanWin,ge_iff_le]
      constructor
      · rintro ⟨h,c⟩
        refine ⟨?_,?_,fun i t => (h i t).2.2.1,fun i t => (h i t).2.2.2.1,?_,?_,?_,?_,?_,
          fun t => (c t).1,fun t => (c t).2,fun i t => (h i t).2.2.2.2.2.2.2.2.2.1,
          fun i t n e => (h i t).1 n e.1 e.2⟩
        · intro i t e
          simpa only [early (d.initiallyOn i) (x.committed i) t e] using (h i t).2.1
        · intro i t u e
          simpa only [prev (d.initiallyOn i) (x.committed i) t u e] using (h i t).2.1
        · intro i t e
          simpa only [early (d.initiallyOn i) (x.committed i) t e,
            early (d.initialPower i) (x.generated i) t e] using (h i t).2.2.2.2.1
        · intro i t u e
          simpa only [prev (d.initiallyOn i) (x.committed i) t u e,
            prev (d.initialPower i) (x.generated i) t u e] using (h i t).2.2.2.2.1
        · intro i t e
          simpa only [early (d.initialPower i) (x.generated i) t e] using (h i t).2.2.2.2.2.1
        · intro i t u e
          simpa only [prev (d.initialPower i) (x.generated i) t u e] using (h i t).2.2.2.2.2.1
        · intro i t
          obtain ⟨_,_,_,_,_,_,lo,mid,hi,_,nn,cap⟩ := h i t
          exact ⟨nn,cap,lo,mid,hi⟩
      · rintro ⟨a,b,up,dn,r,s,g,f,box,load,res,nn,ep⟩
        refine ⟨?_,fun t => ⟨load t,res t⟩⟩
        intro i t
        obtain ⟨v,w,lo,mid,hi⟩ := box i t
        refine ⟨fun n l u => ep i t n ⟨l,u⟩,?_,up i t,dn i t,?_,?_,lo,mid,hi,nn i t,v,w⟩
        all_goals rcases t with ⟨_ | n,h⟩
        · exact a i _ rfl
        · exact b i _ ⟨n,by omega⟩ rfl
        · exact r i _ rfl
        · exact s i _ ⟨n,by omega⟩ rfl
        · exact g i _ rfl
        · exact f i _ ⟨n,by omega⟩ rfl
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d _ x h
      exact ⟨(x.toPlan,x.fee),(rows d x).mp h,rfl,rfl⟩
    · rintro d _ ⟨x,z⟩ h
      exact ⟨⟨x,z⟩,(rows d ⟨x,z⟩).mpr h,rfl,rfl⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
