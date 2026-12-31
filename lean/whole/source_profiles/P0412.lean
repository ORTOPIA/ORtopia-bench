/- The first-stage timetable is common. Slice only the transfer fraction
   when computing each scenario's recourse, platform queues and waiting cost. -/
namespace ScenarioRouting
open ScenarioTransfers
noncomputable section
set_option maxHeartbeats 7200000
set_option maxRecDepth 5000
variable {p : Parameter}
structure Profile (p : Parameter) where
  base : Input p
  fraction : Sc p → (l : Line p) → Visit l → (m : Line p) → Visit m → ℝ

def slice (u : Profile p) (s : Sc p) : Input p := {u.base with fraction := u.fraction s}
def uniform (d : Input p) : Profile p := ⟨d,fun _ => d.fraction⟩

def flowAt (d : Input p) (y : Plan p) (s : Sc p) : Prop :=
  (∀ l (k : Train l) (i : Visit l),
    if k.val < y.count l then
      let incoming := ∑ j : Visit l, if j.val + 1 = i.val then y.load s l k j else 0
      y.alight s l k i = ⌈d.alightFraction s l i * incoming⌉₊ ∧
      y.alight s l k i ≤ incoming ∧ y.load s l k i + y.alight s l k i = incoming + y.board s l k i ∧
      y.load s l k i ≤ d.cap l ∧ (i.val + 1 = p.visits l → y.load s l k i = 0) ∧
      (y.board s l k i : Int) ≤ queue d y s l i (boardAt d y l k i) false
    else y.board s l k i = 0 ∧ y.alight s l k i = 0 ∧ y.load s l k i = 0) ∧
  ∀ l i t, 0 ≤ queue d y s l i t true

def expanded (p : Parameter) : ModelJudge.Model (Profile p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun u => (∑ s, u.base.prob s) = 1 ∧ ∀ s, valid (slice u s)
  feasible := fun u y => timetable u.base y ∧ ∀ s, flowAt (slice u s) y s
  observe := fun _ y => y
  value := fun u y => (∑ l, u.base.cost l * y.count l) +
    u.base.passengerWeight * ∑ s, u.base.prob s * waiting (slice u s) y s
  sense := .min

theorem acceptedUniform (d : Input p) :
    (expanded p).accepts (uniform d) ↔ (model p).accepts d := by
  constructor
  · rintro ⟨h,g⟩
    by_cases w : Nonempty (Sc p)
    · exact g (Classical.choice w)
    · have e : IsEmpty (Sc p) := not_nonempty_iff.mp w
      change ∑ s, d.prob s = 1 at h
      simp at h
  · exact fun h => ⟨h.2.2.2.1,fun _ => h⟩
theorem feasibleUniform (d : Input p) (y : Plan p) :
    (expanded p).feasible (uniform d) y ↔ (model p).feasible d y :=
  ⟨fun h => ⟨h.1,fun s => (h.2 s).1,fun s => (h.2 s).2⟩,
   fun h => ⟨h.1,fun s => ⟨h.2.1 s,h.2.2 s⟩⟩⟩
theorem restriction (d : Input p) (y : Plan p) (v : ℝ) :
    (expanded p).sense = (model p).sense ∧
    (Reachable (expanded p) (uniform d) y v ↔ Reachable (model p) d y v) :=
  ⟨rfl,fun ⟨a,h,e,f⟩ => ⟨a,(feasibleUniform d a).mp h,e,f⟩,
       fun ⟨a,h,e,f⟩ => ⟨a,(feasibleUniform d a).mpr h,e,f⟩⟩

def demo : Profile q := ⟨data 0,fun s => (data (s.val : ℝ)).fraction⟩
theorem branches (s : Sc q) : (model q).accepts (slice demo s) ∧
    (model q).feasible (slice demo s) x := by
  have h : (s.val : ℝ) ≤ 1 := by
    have hs : s.val < 2 := s.isLt
    exact_mod_cast (show s.val ≤ 1 by omega)
  exact ⟨accepted s.val (Nat.cast_nonneg _) h,ride s.val⟩
theorem pricedDemo : (expanded q).value demo x = 3 := by
  rw [← priced]
  dsimp only [expanded,withScenarios]
  rw [Fin.sum_univ_two (fun s => demo.base.prob s * waiting (slice demo s) x s)]
  have h0 : slice demo 0 = data 0 := by
    change data ((0 : Sc q).val : ℝ) = data 0
    rw [Fin.val_zero,Nat.cast_zero]
  have h1 : slice demo 1 = data 1 := by
    change data ((1 : Nat) : ℝ) = data 1
    rw [Nat.cast_one]
  rw [h0,h1]
  rfl

theorem distinguishes : (expanded q).accepts demo ∧
    Reachable (expanded q) demo x 3 ∧ ∀ b, ¬ Reachable (model q) (data b) x 3 := by
  refine ⟨⟨permitted.1.2.2.2.1,fun s => (branches s).1⟩,⟨x,?_,rfl,pricedDemo⟩,?_⟩
  · exact ⟨(ride 0).1,fun s => ⟨(branches s).2.2.1 s,(branches s).2.2.2 s⟩⟩
  · rw [← priced]
    exact gap
end
end ScenarioRouting
#print axioms ScenarioRouting.acceptedUniform
#print axioms ScenarioRouting.feasibleUniform
#print axioms ScenarioRouting.restriction
#print axioms ScenarioRouting.pricedDemo
#print axioms ScenarioRouting.distinguishes
