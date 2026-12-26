noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
open Classical WholeReference
attribute [local instance] Classical.propDecidable
namespace Completion23

variable {p : GParam}
abbrev Aux (p : GParam) := (I p → I p → ℝ) × (I p → I p → I p → ℝ)

-- Only entries absent from the waiting inequality may be filled in.
def restore (d : GInput p) (x : GPlan p) (a : Aux p) : GPlan p :=
  { x with threshold := fun i l => if Visits.active d i l then x.threshold i l else a.1 i l
           remainder := fun i l => if Visits.active d i l then x.remainder i l else a.2 i l }

def supports (d : GInput p) (x : GPlan p) (a : Aux p) : Prop :=
  ∀ i l, ¬ Visits.active d i l → ∀ h,
    Visits.scheduledValue x h d.duration ≤ a.1 i l + a.2 i l h ∧
    0 ≤ a.1 i l ∧ 0 ≤ a.2 i l h

def completed (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw d := (submitted p).Raw d × Aux p
  accepts := (submitted p).accepts
  feasible d z := (submitted p).feasible d z.1 ∧ supports d ((submitted p).observe d z.1) z.2
  observe d z := restore d ((submitted p).observe d z.1) z.2
  value d z := (submitted p).value d z.1
  sense := (submitted p).sense

theorem own (d : GInput p) (x : GPlan p) (hx : (model p).feasible d x) :
    supports d x (x.threshold,x.remainder) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := (Visits.expose d x).mp hx
  exact fun i l _ k => h i l k

theorem fill (d : GInput p) (x : GPlan p) (a : Aux p)
    (hx : (model p).feasible d x) (ha : supports d x a) :
    (model p).feasible d (restore d x a) := by
  obtain ⟨b,c,e,f,g,j,k,m,n,o,q,w,h,r⟩ := (Visits.expose d x).mp hx
  apply (Visits.expose _ _).mpr
  refine ⟨b,c,e,f,g,j,k,m,n,o,q,?_,?_,r⟩
  · intro i l hl
    refine ⟨(w i l hl).1,fun hs => ?_⟩
    change d.showups < i.val - l.val + 1 at hs
    have lt : l.val < i.val := hl
    have u : Visits.active d i l := ⟨lt,by omega⟩
    simp only [restore,if_pos u]
    exact (w i l hl).2 hs
  · intro i l k
    by_cases u : Visits.active d i l
    · simp only [restore,if_pos u]
      exact h i l k
    · simp only [restore,if_neg u]
      exact ha i l u k

theorem total (p : GParam) (d : GInput p) (hd : (model p).accepts d)
    (y : (submitted p).Raw d) (hy : (submitted p).feasible d y) :
    ∃ a, (completed p).feasible d (y,a) := by
  have h := own d _ (Visits.keep d hd y hy)
  exact ⟨_,hy,h⟩

theorem recover (p : GParam) : PlanGraph.Equivalent (WholeReference.model p) (completed p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    refine ⟨(Visits.normalize d x,(x.threshold,x.remainder)),
      ⟨Visits.reverse d hd x hx,own d x hx⟩,?_,rfl⟩
    change restore d (Visits.normalize d x) (x.threshold,x.remainder) = x
    unfold restore Visits.normalize
    congr 1 <;> funext i l <;> by_cases e : Visits.active d i l <;> simp [e]
  · rintro d hd ⟨y,a⟩ ⟨hy,ha⟩
    have h := fill d (Visits.expand d y) a (Visits.keep d hd y hy) ha
    refine ⟨_,h,?_,rfl⟩
    change restore d (Visits.expand d y) a = restore d y a
    unfold restore Visits.expand
    congr 1 <;> funext i l <;> by_cases e : Visits.active d i l <;> simp [e]

end Completion23
end
#print axioms Completion23.total
#print axioms Completion23.recover
