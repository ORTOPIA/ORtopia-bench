"""Additional proof branches using visible-plan obstructions.

The fixtures only describe feasible reference points.  There is no lookup by
submission identity or verdict.  An attempted refutation must
exclude every private lift of the visible plan in the actual submitted model.
If that fails, first/ortopia_try continues the normal graph search.
"""
from whole import distribution_transfer, quota_probe

_OBSTRUCTION = r"""
section
set_option maxHeartbeats 250000
namespace OrtopiaWitness

/-- A separating plan is enough, irrespective of both objective expressions.
    Universally quantify the opposing private variables, rather than choosing
    a convenient (but possibly infeasible) lift. -/
theorem excludesPlan {I P V : Type} {a b : ModelJudge.Model I P V}
    (d : I) (x : a.Raw d) (hd : a.accepts d) (hx : a.feasible d x)
    (separate : ∀ y : b.Raw d, b.observe d y = a.observe d x → b.feasible d y → False) :
    ¬ PlanGraph.Equivalent a b := by
  apply PlanGraph.refOnly d x hd hx
  rintro ⟨y, hy, eq, _⟩
  exact separate y eq hy

end OrtopiaWitness
"""

_MAXIMUM = r"""
namespace OrtopiaWitness

/-- Eliminate an attained upper bound on any nonempty finite family. -/
theorem finitePeak {n : Nat} (hn : 0 < n) (f : Fin n → ℝ) (z : ℝ) :
    ((∀ i, f i ≤ z) ∧ ∃ i, f i = z) ↔ sSup (Set.range f) = z := by
  have greatest : ∀ a, (∀ i, f i ≤ a) → (∃ i, f i = a) → sSup (Set.range f) = a := by
    intro a hu ha
    have h : IsGreatest (Set.range f) a := by
      refine ⟨ha, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact hu i
    exact h.csSup_eq
  constructor
  · exact fun h => greatest z h.1 h.2
  · intro eq
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ f
      (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
    have hu : ∀ i, f i ≤ f m := fun i => hm i (Finset.mem_univ i)
    have he := (greatest (f m) hu ⟨m, rfl⟩).symm.trans eq
    exact ⟨fun i => (hu i).trans_eq he, m, he⟩

end OrtopiaWitness
"""

_WAREHOUSE = r"""
namespace OrtopiaWarehouse
open WholeReference
open scoped BigOperators

def size : Parameter := ⟨1, 0, 0, 0, 0⟩

def input : Input size :=
  ⟨0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, 0, 0,
   fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
   0, 1, 1, fun _ _ => 0, fun _ _ => 0, fun _ => 0, 1,
   fun _ _ => false, fun _ _ => false⟩

def path : Path 0 where
  arc i j := decide (i.val = 0 ∧ j.val = 1)
  order i := i.val

def plan : Plan size :=
  ⟨fun _ => ⟨0, by decide⟩, fun _ _ => false, fun _ _ => false,
   fun _ _ _ => 0, fun _ _ _ => false, fun _ => path, fun _ => path,
   fun s => Fin.elim0 s, fun _ _ => 1, fun _ _ => 0, fun _ _ => 0⟩

theorem directPath : pathOk path (fun _ => false) 1 := by
  refine ⟨rfl, ?_, ?_, ?_, fun i => Fin.elim0 i, ?_⟩
  · change (∑ j : Fin 2, bit (path.arc (first 0) j)) = 1
    rw [Fin.sum_univ_two]
    change (0 : ℝ) + 1 = 1
    exact zero_add _
  · change (∑ i : Fin 2, bit (path.arc i (last 0))) = 1
    rw [Fin.sum_univ_two]
    change (1 : ℝ) + 0 = 1
    exact add_zero _
  · decide
  · intro a b _ ha hb
    have ea : a = first 0 := by
      have h : ∀ i : Fin 2, i ≠ last 0 → i = first 0 := by decide
      exact h a ha
    have eb : b = last 0 := by
      have h : ∀ i : Fin 2, i ≠ first 0 → i = last 0 := by decide
      exact h b hb
    subst a
    subst b
    change ((0 : Nat) : ℝ) + 1 - 1 * (1 - 1) ≤ ((1 : Nat) : ℝ)
    simp

theorem feasible : (gold size).feasible input (plan, (1 : ℝ)) := by
  refine ⟨?_, ?_, fun _ => directPath, fun a => Fin.elim0 a,
    fun s => Fin.elim0 s, ?_⟩
  · refine ⟨?_, fun s => Fin.elim0 s, fun _ s => Fin.elim0 s,
        fun _ u => Fin.elim0 u, fun s => Fin.elim0 s, ?_, fun a => Fin.elim0 a, ?_⟩
    · intro r
      simp [input, Order, size]
    · intro r
      simp [input, Shelf, size]
    · intro a b _ h
      exact Bool.noConfusion h
  · refine ⟨?_, fun a => Fin.elim0 a, fun _ s => Fin.elim0 s, fun a => Fin.elim0 a,
        fun _ s => Fin.elim0 s, fun _ s => Fin.elim0 s, fun _ _ s => Fin.elim0 s⟩
    intro r j
    exact ⟨zero_le_one, fun _ => by simp [input, plan]⟩
  · exact ⟨fun _ => le_rfl, ⟨0, by decide⟩, rfl⟩

end OrtopiaWarehouse
end
"""

_WAREHOUSE_PROBE = r"""  | ortopia_try 40000 =>
    apply Pilot.Finding.different
    intro equiv
    refine OrtopiaWitness.excludesPlan (a := gold OrtopiaWarehouse.size)
      (b := submitted OrtopiaWarehouse.size) OrtopiaWarehouse.input
      (OrtopiaWarehouse.plan, (1 : ℝ)) (Nat.zero_lt_succ 0) OrtopiaWarehouse.feasible ?_ (equiv OrtopiaWarehouse.size)
    intro y hplan hy
    change y = OrtopiaWarehouse.plan at hplan
    subst y
    have row := __CLAUSE__
    have hit := row ⟨0, Nat.zero_lt_succ 0⟩ (Fin.last OrtopiaWarehouse.size.shelves).castSucc
    simp only [if_pos rfl] at hit
    exact (one_ne_zero : (1 : ℝ) ≠ 0) hit
"""

_DELIVERY = r"""
namespace OrtopiaDelivery
open WholeReference

/-- Right-folded routes accumulate the first vertex and the remaining cost.
    This holds for any start and end, including depot endpoints, repeated
    visits and the empty route. -/
theorem foldDistance {n : Parameter} (d : Input n) (a b : Node n) (stops : List (Fin n)) :
    (let u := stops.foldr (fun i t => (some i, d.distance (some i) t.1 + t.2))
      (b, (0 : ℝ))
     d.distance a u.1 + u.2) = distanceAlong d b a stops := by
  induction stops generalizing a with
  | nil => simp [distanceAlong]
  | cons i rest ih =>
    change d.distance a (some i) + _ =
      d.distance a (some i) + distanceAlong d b (some i) rest
    exact congrArg (fun z => d.distance a (some i) + z) (ih (some i))

def input : Input 1 :=
  ⟨fun _ => 0, fun _ => 0, fun _ _ => 0, 1, 1, 0, 0, 0, 0⟩
def outbound : Operation 1 := ⟨none, [0], [], some 0⟩
def inbound : Operation 1 := ⟨some 0, [], [], none⟩
def plan : Plan 1 := ⟨insert outbound (insert inbound ∅), fun _ => true⟩

theorem valid : legal input := by
  simp [legal, input]

theorem feasiblePlan : feasible input plan := by
  have split : ∀ v : Node 1, v = none ∨ v = some 0 := by
    rintro (_ | i)
    · exact .inl rfl
    · exact .inr (congrArg some (Fin.eq_zero i))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp [plan, allowed, outbound, inbound, input]
  · intro v
    rcases split v with rfl | rfl <;> simp [plan, visits, outbound]
  · intro v
    rcases split v with rfl | rfl <;>
      simp only [plan, Finset.filter_insert, Finset.filter_empty] <;>
      simp [outbound, inbound]
  · intro v
    rcases split v with rfl | rfl <;>
      simp only [plan, Finset.filter_insert, Finset.filter_empty] <;>
      simp [outbound, inbound]
  · intro S noDepot v mem _
    rcases split v with rfl | rfl
    · exact False.elim (noDepot mem)
    · exact ⟨outbound, by simp [plan], noDepot, mem⟩
  · exact ⟨inbound, by simp [plan], rfl⟩
end OrtopiaDelivery
end
"""

_DELIVERY_PROBE = r"""  | ortopia_try 300000 =>
    apply Pilot.Finding.different
    intro equiv
    refine OrtopiaWitness.excludesPlan (a := gold 1) (b := submitted 1)
      OrtopiaDelivery.input OrtopiaDelivery.plan OrtopiaDelivery.valid
      OrtopiaDelivery.feasiblePlan ?_ (equiv 1)
    intro y hplan hy
    change y = OrtopiaDelivery.plan at hplan
    subst y
    have member : OrtopiaDelivery.outbound ∈ OrtopiaDelivery.plan.selected := by
      simp [OrtopiaDelivery.plan]
    have absent := (hy.1 OrtopiaDelivery.outbound member).1.2 0 (by simp [OrtopiaDelivery.outbound])
    exact absent.2 rfl
"""


def _conjunct(hypothesis, index):
    """A search hint for right-associated conjunctions, checked by Lean.

    Picking another conjunct or changing the candidate can only make the
    tactic fail. The kernel still requires a contradiction from its actual
    content, with no trusted assumption about the number or order of rows.
    """
    return "And.left " + "(And.right " * index + hypothesis + ")" * index


def alternatives(pid):
    from whole import early187, middle187, late187, signed490
    for addon in (signed490, early187, middle187, late187):
        extra = addon.alternatives(pid)
        if extra[2]:
            return extra
    from whole import (network29, plans29, inventory29, route29, additional29,
                       quantum29, fifo29, fleet29, boarding29)
    for extension in (network29, plans29, inventory29, route29, additional29,
                      quantum29, fifo29, fleet29, boarding29):
        package = extension.alternatives(pid)
        if package[2]:
            return package
    if pid == "P0048":
        from whole import pair_probe
        return pair_probe.alternatives(pid)
    if pid == "P0051":
        from whole import terminal_probe
        return terminal_probe.alternatives(pid)
    if pid == "P0082":
        from whole import measure_probe
        return measure_probe.alternatives(pid)
    if pid == "P0058":
        return quota_probe.alternatives(pid)
    if pid == "P0174":
        # Direct start-to-finish path. Probe the start-time clause at the
        # first sentinel with positive arrival, retaining the attained peak.
        branch = _WAREHOUSE_PROBE.replace("__CLAUSE__", _conjunct("hy", 20))
        return (), _OBSTRUCTION + _MAXIMUM + _WAREHOUSE, branch
    if pid == "P0177":
        return (), _OBSTRUCTION + _DELIVERY, _DELIVERY_PROBE
    return distribution_transfer.alternatives(pid)
