"""Supplemental Lean proofs of the public plan-and-value obligations.

The goal contains the actual submission and the pinned reference. Nothing
here can certify a result without type checking both and replaying the proof.
"""

_P0011 = (r"""
namespace Fleet
open scoped BigOperators
open WholeReference
def charging {p : Parameter} : N p → Bool
  | .inr (.inr _) => true
  | _ => false
theorem charge {p : Parameter} (i : N p) :
    (∃ f : F p, i = .inr (.inr f)) ↔ charging i = true := by
  rcases i with a | (b | c) <;> simp [charging]
theorem locate {p : Parameter} (i : N p) (h : i ≠ .inl false ∧ i ≠ .inl true) :
    ∃ j : Visit p, i = .inr j := by
  rcases i with (a|b)
  · cases a <;> simp at h
  · exact ⟨b,rfl⟩
theorem atVisit {p : Parameter} (i : Visit p) :
    (Sum.inr i : N p) ≠ .inl false ∧ (Sum.inr i : N p) ≠ .inl true := by simp
theorem atJob {p : Parameter} (i : N p) (h : i ≠ .inl true) (h' : charging i = false) :
    (∃ a, i = .inr (.inl a)) ∨ i = .inl false := by
  rcases i with ((_|_)|(_|_)) <;> simp [charging] at *
theorem bit (a b : Bool) :
    ((if a = true then 1 else 0 : ℝ) = (if b = true then 1 else 0 : ℝ)) ↔ a = b := by
  cases a <;> cases b <;> simp
theorem first (a b c d : ℝ) : a + b + c + d ≤ 3 ↔ c + d ≤ 3 - a - b := by
  constructor <;> intro h <;> linarith
theorem second (a b c : ℝ) : a - b ≤ 1 - c ↔ a + c - 1 ≤ b := by
  constructor <;> intro h <;> linarith
theorem duration (a b c : ℝ) : a - (b - c) = a - b + c := by ring
theorem line (m x a b c : ℝ) : a + b - m*(1-x) ≤ c ↔ m*(x-1) ≤ c - a - b := by
  constructor <;> intro h <;> linarith
theorem sumWait {p : Parameter} (x : Plan p) :
    (∑ i : N p, if i ≠ .inl false ∧ i ≠ .inl true then x.start i - x.arrival i else 0)
      = ∑ i : Visit p, (x.start (.inr i) - x.arrival (.inr i)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp
end Fleet
""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.equivalent
    intro p
    have feas : ∀ (d : GInput p) (x : GPlan p), (gold p).feasible d x ↔ (submitted p).feasible d x := by
      intro d x
      simp only [gold, WholeReference.model, submitted, ge_iff_le, Bool.not_eq_true, Fleet.bit]
      have ht : True := trivial
      ortopia_open ht [chargeDuration, finish, depot]
      simp only [Fleet.charge (p := p), Fleet.duration, mul_comm d.chargeTime]
      constructor
      · intro h
        obtain ⟨pro, jobs, ch, visits, arcs, mates, prior, travel, bd, orders, queue, wait⟩ := h
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mates, ?_, ?_, ?_, ?_, ?_, ?_, ?_, prior, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i j h
          apply pro
          tauto
        · rintro i ⟨a,rfl⟩
          exact ⟨(jobs a).2.1,(jobs a).1⟩
        · intro i hi
          obtain ⟨a,rfl⟩ := (Fleet.charge (p := p) i).mpr hi
          exact ⟨(ch a).2,(ch a).1⟩
        · intro i hi
          obtain ⟨v,rfl⟩ := Fleet.locate (p := p) i hi
          exact ⟨(visits v).1,le_trans (le_of_eq (visits v).1.symm) (visits v).2.1⟩
        · rintro i k ⟨a,rfl⟩
          exact (jobs a).2.2 k
        · rintro i j k ⟨⟨hi,hj⟩,ne⟩
          obtain ⟨v,rfl⟩ := Fleet.locate (p := p) i hi
          obtain ⟨w,rfl⟩ := Fleet.locate (p := p) j hj
          exact (Fleet.first ..).mpr ((arcs v w k).1 (fun h => ne (congrArg _ h)))
        · rintro i j ⟨a,b⟩
          exact (travel i j a b).2.1
        · rintro i j k ⟨hi,hj⟩
          obtain ⟨v,rfl⟩ := Fleet.locate (p := p) i hi
          obtain ⟨w,rfl⟩ := Fleet.locate (p := p) j hj
          exact (Fleet.second ..).mpr (arcs v w k).2
        · intro i
          refine ⟨(bd i).2.2.1,fun hi => ?_⟩
          obtain ⟨v,rfl⟩ := Fleet.locate (p := p) i hi
          exact (visits v).2.2.1
        · rintro i j ⟨a,b⟩
          exact (travel i j a b).1
        · exact fun i => ⟨(bd i).1,(bd i).2.1⟩
        · rintro i j ⟨hi,hj⟩
          rcases hi with ⟨a,rfl⟩ | rfl <;>
            exact (travel _ j (by simp) hj).2.2.1 rfl
        · rintro i j ⟨hi,hj⟩
          have ne : i ≠ .inl true := by
            rintro rfl
            simp [Fleet.charging] at hi
          exact (travel i j ne hj).2.2.2.1 hi.symm
        · intro i
          refine ⟨(bd i).2.2.2.1,fun hi => ?_⟩
          obtain ⟨v,rfl⟩ := Fleet.locate (p := p) i hi
          exact (visits v).2.2.2
        · exact fun i => (bd i).2.2.2.2
        · rintro i j ⟨hi,hj⟩
          exact sub_le_iff_le_add.mpr (travel i j hi hj).2.2.2.2.1
        · rintro i j ⟨hi,hj,ne⟩
          exact (travel i j hi hj).2.2.2.2.2 ne
        · exact fun i j => (orders i j).1
        · exact fun i j => (orders i j).2
        · rintro a b ⟨ne,h⟩
          exact (Fleet.line ..).mpr (queue a b ne h)
        · rintro a b ⟨ne,h⟩
          exact (Fleet.line ..).mpr (wait a b ne h)
      · intro h
        obtain ⟨pro, jobs, ch, visits, own, diff, drv, link, mates, load, wt, bat,
          jobB, chargeB, arrival, windows, prior, lower, upper, ord, rev, queue, wait⟩ := h
        refine ⟨?_, ?_, ?_, ?_, ?_, mates, prior, ?_, ?_, fun i j => ⟨ord i j, rev i j⟩, ?_, ?_⟩
        · intro i j hi
          apply pro
          tauto
        · intro a
          have j := jobs (.inr (.inl a)) ⟨a,rfl⟩
          exact ⟨j.2,j.1,fun k => own _ k ⟨a,rfl⟩⟩
        · intro c
          have r := ch (.inr (.inr c)) rfl
          exact ⟨r.2,r.1⟩
        · intro i
          have s := Fleet.atVisit (p := p) i
          have v := visits (.inr i) s
          exact ⟨v.1,le_trans (le_of_eq v.1) v.2,(load _).2 s,(arrival _).2 s⟩
        · intro i j k
          have a := Fleet.atVisit (p := p) i
          have b := Fleet.atVisit (p := p) j
          exact ⟨fun ne => (Fleet.first ..).mp (diff _ _ k ⟨⟨a,b⟩,fun e => ne (Sum.inr.inj e)⟩),
              (Fleet.second ..).mp (link _ _ k ⟨a,b⟩)⟩
        · intro i j hi hj
          refine ⟨wt i j ⟨hi,hj⟩, drv i j ⟨hi,hj⟩, ?_, ?_, ?_, ?_⟩
          · exact fun h => jobB i j ⟨Fleet.atJob (p := p) i hi h,hj⟩
          · exact fun h => chargeB i j ⟨h.symm,hj⟩
          · exact sub_le_iff_le_add.mp (lower i j ⟨hi,hj⟩)
          · exact fun ne => upper i j ⟨hi,hj,ne⟩
        · intro i
          exact ⟨(bat i).1,(bat i).2,(load i).1,(arrival i).1,windows i⟩
        · exact fun a b ne he => (Fleet.line ..).mp (queue a b ⟨ne,he⟩)
        · exact fun a b ne he => (Fleet.line ..).mp (wait a b ⟨ne,he⟩)
    have obj : ∀ (d : GInput p) (x : GPlan p), (gold p).feasible d x →
        (gold p).value d x = (submitted p).value d x := by
      intro d x hx
      simp only [gold, WholeReference.model, submitted, Fleet.sumWait (p := p)]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      split
      · rfl
      · next h =>
          have hp := hx.1
          ortopia_open hp [finish, depot]
          have hf := hp i j (by tauto)
          ortopia_open hf [bit]
          simp [hf]
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x h => ⟨x,(feas d x).mp h,rfl,(obj d x h).symm⟩
    · exact fun d _ x h => ⟨x,(feas d x).mpr h,rfl,obj d x ((feas d x).mpr h)⟩
""")

_PROOFS = {
    "P0011": _P0011,
}


def alternatives(pid):
    helpers, tactic = _PROOFS.get(pid, ("", ""))
    return (), helpers, tactic

