import Bridge
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open Interior WholeReference
open MeasureTheory
def symmetricPool (a : Prior) (s : Strategies) : Prop :=
  (∀ i c, s.first i c = Measure.dirac a.val) ∧
  (∀ i p, s.posterior i p = s.posterior (!i) p) ∧
  ∀ i p q w, supportHistory i p q w →
    s.second (!i) p q (w.elim none fun j => some (!j)) = s.second i p q w
theorem allPlans (a : Prior) :
    ∃ y : Strategies, (gold Baseline.par).feasible a.val y ∧ symmetricPool a y ∧
      supportHistory true 0 a.val (some true) ∧
      (∀ x, (submitted Baseline.par).feasible a.val x →
        x.second true 0 a.val (some true) ≠ y.second true 0 a.val (some true)) := by
  let s := assessment a
  have v := Pool.valid a.property.1 (s:=s) (fun _ _ => rfl) (equilibrium a)
  refine ⟨Pool.changeAtZero s,v,⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩,?_,?_⟩
  · intro i p q w _
    cases i <;> cases w with
    | none => simp [Pool.changeAtZero,Pool.test,s,assessment,Option.elim]
    | some j => cases j <;> simp [Pool.changeAtZero,Pool.test,s,assessment,Option.elim]
  · norm_num [supportHistory,sale,a.property.1]
  · intro x hx
    have e : (Pool.changeAtZero s).second true 0 a.val (some true) = Measure.dirac 0 :=
      if_pos (Or.inl ⟨rfl,rfl⟩)
    rw [e]
    exact Pool.notZero a.property.1 x hx
def answers (a : Prior) (x y : Strategies) : Prop :=
  (gold Baseline.par).feasible a.val y ∧ symmetricPool a y ∧ y.first = x.first ∧ y.posterior = x.posterior ∧
  (∀ i p q w, supportHistory i p q w → y.second i p q w = x.second i p q w) ∧
  (gold Baseline.par).value a.val y = (submitted Baseline.par).value a.val x
theorem result (a : Prior) :
    (∃ x, (submitted Baseline.par).feasible a.val x ∧ answers a x x) ∧
    (∀ x, (submitted Baseline.par).feasible a.val x → ∃ y, answers a x y) ∧
    (∃ y : Strategies, (gold Baseline.par).feasible a.val y ∧ symmetricPool a y ∧
      supportHistory true 0 a.val (some true) ∧
      (∀ x, (submitted Baseline.par).feasible a.val x →
        x.second true 0 a.val (some true) ≠ y.second true 0 a.val (some true))) := by
  obtain ⟨g,t,_,v⟩ := pooling a
  have sym : symmetricPool a (assessment a) := by
    refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro i p q w _
    cases i <;> cases w with
    | none => rfl
    | some j => cases j <;> rfl
  refine ⟨⟨_,t,g,sym,rfl,rfl,fun _ _ _ _ _ => rfl,v⟩,?_,allPlans a⟩
  intro x hx
  obtain ⟨y,hg,f,b,s,sw,post,first,e⟩ := Interior.Lift.sound a x hx
  exact ⟨y,hg,⟨first,post,sw⟩,f,b,s,e⟩
end R15
end
#check R15.result
#print axioms R15.result
