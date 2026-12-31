/- The clock origin is data, separate from whether a tariff is
   common to all sites. Keep the costs of distinct physical sites distinct. -/
namespace EnergyClock
open TariffClock
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 4900
variable {p : Parameter}

def shift (u : Input p) (a : ℝ) : Input p :=
  {u with beginTrip := fun i => u.beginTrip i + a,
          endTrip := fun i => u.endTrip i + a}

structure Profile (p : Parameter) where
  base : Input p
  origin : ℝ
  tariff : Site p → Time p → ℝ

def embed (u : Input p) (a : ℝ) : Profile p := ⟨shift u a,a,u.tariff⟩
def shared (u : Input p) (a : ℝ) (price : Time p → ℝ) : Profile p := ⟨u,a,fun _ => price⟩
def normalize (u : Profile p) : Input p := {shift u.base (-u.origin) with tariff := u.tariff}

def expanded (p : Parameter) : ModelJudge.Model (Profile p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun u => (model p).accepts (normalize u)
  feasible := fun u x => feasible (normalize u) x
  observe := fun _ x => x
  value := fun u x => (model p).value (normalize u) x
  sense := .min

theorem roundtrip (u : Input p) (a : ℝ) : normalize (embed u a) = u := by
  simp [normalize,embed,shift]
theorem restriction (u : Input p) (a : ℝ) (x : Plan p) (v : ℝ) :
    ((expanded p).accepts (embed u a) ↔ (model p).accepts u) ∧
    (Reachable (expanded p) (embed u a) x v ↔ Reachable (model p) u x v) := by
  change ((model p).accepts (normalize (embed u a)) ↔ _) ∧
    (Reachable (model p) (normalize (embed u a)) x v ↔ _)
  rw [roundtrip]
  exact ⟨Iff.rfl,Iff.rfl⟩
theorem representable (u : Input p) :
    (∃ price : Time p → ℝ, ∀ s t, u.tariff s t = price t) ↔
    ∀ i j t, u.tariff i t = u.tariff j t := by
  constructor
  · rintro ⟨price,H⟩ i j t
    exact (H i t).trans (H j t).symm
  · intro h
    refine ⟨u.tariff u.depotSite,fun s t => h s _ t⟩
theorem tariffGap : ¬ ∃ price : Time q → ℝ, ∀ s t, (d 1).tariff s t = price t := by
  intro h
  have z := (representable _).mp h 0 1 0
  norm_num [d] at z

theorem bill (u : Input p) (x : Plan p) :
    (model p).value u x = (submitted p).value u x := by
  dsimp only [model,submitted]
  simp only [bit,Nat.cast_add,Nat.cast_sum,← Finset.sum_div]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Site p))) (t := (Finset.univ : Finset (Fin 3)))]
  ring

theorem sharedBill (price : Time q → ℝ) (a : Nat) :
    (expanded q).value (shared (d 1) 1 price) (plan a) = 2 + flat price a := by
  dsimp only [expanded,model,normalize,shared,shift,d,plan,q,flat]
  norm_num [Trip,Station,Charger,bit,Fin.sum_univ_succ,Fin.sum_univ_zero]

theorem rebase : shift (d 0) 1 = d 1 := by
  simp [d,shift]
theorem counterexampleResolved :
    Reachable (submitted q) (d 1) (plan 0) 5 ∧
    Reachable (expanded q) ⟨d 1,1,(d 1).tariff⟩ (plan 0) 5 ∧
    ¬ (model q).feasible (d 1) (plan 0) := by
  refine ⟨⟨_,candidate,rfl,(bill _ _).symm.trans different.1⟩,?_,early⟩
  rw [← rebase]
  exact (restriction (d 0) 1 _ _).2.mpr ⟨_,reference 0,rfl,different.1⟩

/-- For one-based physical time and a genuinely single tariff the
    frozen candidate and the normalized checker realize the same record.
    This witness does not use a site-specific price in the common input. -/
theorem sharedDispatch (price : Time q → ℝ) :
    let u := shared (d 1) 1 price
    let z := {(d 1) with tariff := fun _ => price}
    (expanded q).accepts u ∧
    Reachable (expanded q) u (plan 0) (2 + flat price 0) ∧
    Reachable (submitted q) z (plan 0) (2 + flat price 0) := by
  dsimp only
  refine ⟨accepted 1,⟨_,?_,rfl,sharedBill price 0⟩,⟨_,?_,rfl,?_⟩⟩
  · have E : normalize (shared (d 1) 1 price) = {(d 0) with tariff := fun _ => price} := by
      simp [normalize,shared,shift,d]
    change feasible (normalize (shared (d 1) 1 price)) (plan 0)
    rw [E]
    exact reference 0
  · exact candidate
  · rw [← bill]
    exact sharedBill price 0

theorem aligned : normalize (embed (d 0) 1) = d 0 ∧
    Reachable (expanded q) (embed (d 0) 1) (plan 0) 5 ∧
    Reachable (expanded q) (embed (d 0) 1) (plan 1) 6 ∧
    ∀ price, (expanded q).value (shared (d 1) 1 price) (plan 0) =
      (expanded q).value (shared (d 1) 1 price) (plan 1) := by
  refine ⟨roundtrip _ _,(restriction _ _ _ _).2.mpr ⟨_,reference 0,rfl,different.1⟩,
    (restriction _ _ _ _).2.mpr ⟨_,reference 1,rfl,different.2⟩,?_⟩
  intro price
  rw [sharedBill,sharedBill,tied]

end
end EnergyClock
#print axioms EnergyClock.roundtrip
#print axioms EnergyClock.restriction
#print axioms EnergyClock.representable
#print axioms EnergyClock.tariffGap
#print axioms EnergyClock.bill
#print axioms EnergyClock.sharedBill
#print axioms EnergyClock.rebase
#print axioms EnergyClock.counterexampleResolved
#print axioms EnergyClock.sharedDispatch
#print axioms EnergyClock.aligned
