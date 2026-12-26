-- A daily catalogue can contain moves which can never be used. Filtering
-- by the original routing and capacity restrictions is independent of the
-- policy. Optimality at every state is stronger than optimality at start.
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
namespace Reform38
open PhysicalFreight Freight

variable {p : GParam}

theorem unchanged (d : Input p) (x : Policy p) :
    ((WholeReference.model p).feasible (encoded d) x ↔
      (WholeReference.model p).feasible d x) ∧
    (WholeReference.model p).observe (encoded d) x = (WholeReference.model p).observe d x ∧
    (WholeReference.model p).value (encoded d) x = (WholeReference.model p).value d x := by
  refine ⟨?_, rfl, rfl⟩
  constructor
  · intro h s
    exact ⟨(sameActions d s _).mp (h s).1, (h s).2⟩
  · intro h s
    exact ⟨(sameActions d s _).mpr (h s).1, (h s).2⟩

theorem policies (d : Input p) (hd : (WholeReference.model p).accepts d) (x : Policy p) :
    (_root_.submitted p).feasible (encoded d) (x.choose, x.worth) ↔
      (WholeReference.model p).feasible d x ∧
      ∀ z : Policy p, (WholeReference.model p).feasible d z → ∀ s, z.worth s ≤ x.worth s := by
  rw [matchRows d x]
  constructor
  · exact fun h => ⟨h.1, dominates d hd x.worth h.2⟩
  · rintro ⟨hx, upper⟩
    obtain ⟨z,hz,best⟩ := solution d hd
    have e : x.worth = z.worth := funext fun s =>
      le_antisymm (dominates d hd z.worth best x hx s) (upper z hz s)
    exact ⟨hx, e.symm ▸ best⟩

theorem valid : ∀ q : WholeReference.Parameter,
    (WholeReference.model q).sense = .max ∧ (_root_.submitted q).sense = .max ∧
    ∀ d, (WholeReference.model q).accepts d →
      (_root_.submitted q).accepts (encoded d) ∧
      (∀ s a, actionOK (encoded d) s a ↔ actionOK d s a) ∧
      (∀ x : Policy q,
        ((WholeReference.model q).feasible (encoded d) x ↔
          (WholeReference.model q).feasible d x) ∧
        (WholeReference.model q).observe (encoded d) x = (WholeReference.model q).observe d x ∧
        (WholeReference.model q).value (encoded d) x = (WholeReference.model q).value d x) ∧
      (∀ x : Policy q, (_root_.submitted q).feasible (encoded d) (x.choose, x.worth) ↔
        (WholeReference.model q).feasible d x ∧
        ∀ z : Policy q, (WholeReference.model q).feasible d z → ∀ s, z.worth s ≤ x.worth s) ∧
      (∃ y, (_root_.submitted q).feasible (encoded d) y) ∧
      (∀ y, (_root_.submitted q).feasible (encoded d) y →
        ∃ x, (WholeReference.model q).feasible d x ∧
          (WholeReference.model q).observe d x = (_root_.submitted q).observe (encoded d) y ∧
          (WholeReference.model q).value d x = (_root_.submitted q).value (encoded d) y ∧
          ∀ z, (WholeReference.model q).feasible d z →
            (WholeReference.model q).value d z ≤ (WholeReference.model q).value d x) ∧
      (∀ v : ℝ, (∃ x, (WholeReference.model q).feasible d x ∧ v ≤ (WholeReference.model q).value d x) ↔
        (∃ y, (_root_.submitted q).feasible (encoded d) y ∧ v ≤ (_root_.submitted q).value (encoded d) y)) := by
  intro q
  refine ⟨rfl,rfl,?_⟩
  intro d hd
  obtain ⟨actions,_,levels⟩ := (ortopiaTransfer q).2 d hd
  refine ⟨by trivial, actions, unchanged d, policies d hd, ?_, ?_, levels⟩
  · obtain ⟨x,hx⟩ := solution d hd
    exact ⟨(x.choose,x.worth), (matchRows d x).mpr hx⟩
  · rintro ⟨a,v⟩ hy
    have h := (policies d hd ⟨a,v⟩).mp hy
    exact ⟨⟨a,v⟩, h.1, rfl, rfl, fun z hz => h.2 z hz d.start⟩

end Reform38
end
#print axioms Reform38.unchanged
#print axioms Reform38.policies
#print axioms Reform38.valid
