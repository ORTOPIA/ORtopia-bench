"""Probe station conversions with one waiting minute inside a closed tour.

The line goes from depot to platform, runs, waits, turns, runs and
returns. A permutation of the running arcs alone may preserve all
no-wait balances. The wait exposes any disagreement on the station
where the incoming run ends. The reference proof checks every minute.
"""


def applicable(reference, compiled):
    return (compiled.get("observe") == "x"
            and all(s in reference for s in ("def origin ", "def dest ", "abbrev Arc := Fin 12",
                "abbrev Minute := Fin 481", "def headway ", "def departed ", "def returned "))
            and all(s in compiled.get("feasible", "") for s in (".useArc", ".running", "∑", "Int")))


def trial(reference, compiled, index=0):
    if not applicable(reference, compiled) or type(index) is not int or index < 0:
        raise ValueError("invalid wait arc trial")
    return _TRIAL.replace("Trial0", f"Trial{index}").replace("@slots@", _SLOTS)


_SLOTS = """show slot 8 = 0 from rfl,show (8:Arc).val = 8 from rfl,show (0:Minute).val = 0 from rfl,
        show slot 4 = 1 from rfl,show (4:Arc).val = 4 from rfl,show (1:Minute).val = 1 from rfl,
        show slot 1 = 2 from rfl,show (1:Arc).val = 1 from rfl,show (2:Minute).val = 2 from rfl,
        show slot 6 = 3 from rfl,show (6:Arc).val = 6 from rfl,show (3:Minute).val = 3 from rfl,
        show slot 5 = 4 from rfl,show (5:Arc).val = 5 from rfl,show (4:Minute).val = 4 from rfl,
        show slot 10 = 5 from rfl,show (10:Arc).val = 10 from rfl,show (5:Minute).val = 5 from rfl"""


_TRIAL = """namespace Trial0
open WholeReference
open scoped BigOperators
private abbrev p0 : GParam := 1
private def d0 : GInput p0 := ⟨fun _ => 2,fun _ => 1,1,fun _ => 1,fun _ => 0,
  fun _ => 0,fun _ => 0,fun _ _ => 0,1,1⟩
private def active : Finset Arc := {8,4,1,6,5,10}
private def slot (a : Arc) : Minute :=
  if a = 8 then 0 else if a = 4 then 1 else if a = 1 then 2 else if a = 6 then 3 else if a = 5 then 4 else 5
private def x0 : GPlan p0 := ⟨fun _ a s => decide (a ∈ active ∧ s = slot a),fun _ => 2,
  fun _ _ => 1,fun _ _ _ => 0⟩

private theorem sumActive (f : Arc → Nat) : (∑ a ∈ active, f a) =
    f 8 + (f 4 + (f 1 + (f 6 + (f 5 + f 10)))) := by
  unfold active
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem dur (l : Line) (a : Arc) : duration d0 l a = 1 := by
  simp [duration,d0]

private theorem trips (l : Line) (f : Arc → Minute → Prop) :
    WholeReference.count x0 l f =
      ∑ a ∈ active, if f a (slot a) then 1 else 0 := by
  unfold WholeReference.count
  rw [← Finset.sum_subset (Finset.subset_univ active)]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_eq_single_of_mem (slot a) (Finset.mem_univ _)]
    · simp [x0,ha]
    · intro s _ ne
      simp [x0,ne]
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro t _
    simp [x0,ha]

def sampleInput : Option (Sigma GInput) := some ⟨p0,d0⟩
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 180000 =>
    refine some ⟨p0,d0,?_⟩
    norm_num [gold, WholeReference.model,d0]
  | exact none
private theorem schedule : (gold p0).feasible d0 x0 := by
  change feasible d0 x0
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro l a t h
    simp [x0,active] at h
    obtain ⟨ha,rfl⟩ := h
    simp only [legalArc,dur]
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro k
    norm_num [d0,x0,Line,Fin.sum_univ_succ]
  · exact le_rfl
  · intro k l t ht
    rw [departed,returned,trips,trips,sumActive,sumActive]
    simp only [dur,@slots@,x0]
    have h : k.val = 0 ∨ k.val = 1 := by omega
    rcases h with h|h <;> norm_num [h] <;> split_ifs <;> omega
  · intro k l
    rw [departed,returned,trips,trips,sumActive,sumActive]
    simp only [dur,@slots@]
    have h : k.val = 0 ∨ k.val = 1 := by omega
    rcases h with h|h <;> norm_num [h]
  · intro l n t
    rw [trips,trips,sumActive,sumActive]
    simp only [dur,show origin 1 = 1 from rfl, show dest 1 = 1 from rfl, show origin 8 = 4 from rfl,show dest 8 = 0 from rfl,
        show origin 4 = 0 from rfl,show dest 4 = 1 from rfl,
        show origin 6 = 1 from rfl,show dest 6 = 2 from rfl,
        show origin 5 = 2 from rfl,show dest 5 = 3 from rfl,
        show origin 10 = 3 from rfl,show dest 10 = 4 from rfl,
        @slots@]
    simp only [Fin.ext_iff,show (5:Minute).val = 5 from rfl,show (0:Minute).val = 0 from rfl,show (1:Minute).val = 1 from rfl,show (2:Minute).val = 2 from rfl,show (3:Minute).val = 3 from rfl,show (4:Minute).val = 4 from rfl]
    have h : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨ n.val = 3 := by omega
    rcases h with h|h|h|h <;> norm_num [h] <;> split_ifs <;> omega
  · intro l i t
    have hn : ∀ a b : Nat, ¬ (a ≤ b ∧ b < a) := by intros; omega
    simp only [headway,trips]
    have hm : min 481 (t.val + (d0.headwaySeconds l + 59) / 60) = t.val :=
      min_eq_right (show t.val + 0 ≤ 481 from Nat.le_of_lt t.isLt)
    simp only [hm,hn,and_false,if_false,Finset.sum_const_zero]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · intro l i k
    simp only [deviation,trips]
    norm_num [d0,x0]

private theorem atOne (B : Prop) [Decidable B] (a : Arc) :
    (∑ s : Minute, if B ∧ s.val + 1 = (2:Minute).val ∧ x0.useArc 0 a s = true then (1:Int) else 0) =
      if B ∧ x0.useArc 0 a 1 = true then 1 else 0 := by
  rw [Finset.sum_eq_single_of_mem (1 : Minute) (Finset.mem_univ _)]
  · simp only [show (1:Minute).val + 1 = (2:Minute).val from rfl,true_and]
  · intro s _ ne
    have hn : s.val + 1 ≠ (2:Minute).val := by
      intro h
      exact ne (Fin.ext (Nat.succ.inj h))
    simp only [hn,false_and,and_false,if_false]

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1200000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold p0) (b := submitted p0)
      d0 x0 (admitted.get (by rfl)).2.property schedule ?_ (h p0)
    rintro ⟨y,hy,hp,_⟩
    change y = x0 at hp
    subst y
    have balance := hy.2.1 0 1 2
    dsimp only [d0] at balance
    simp only [ite_self, atOne] at balance
    revert balance
    decide
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome
"""
