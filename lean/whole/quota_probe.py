"""Try a positive unused quota in the first stage with no outstanding orders."""

_FIXTURE = r"""
open WholeReference
namespace OrtopiaQuota
def p : GParam := ⟨0, 0, 1, 0, 0, 0, 1, fun _ => 0⟩
def req : Demand p 0 :=
  ⟨fun _ _ => false, fun _ _ => false, fun _ _ => 0, fun _ => 0, fun _ _ => 0⟩
def alloc : Allocation p 0 := ⟨fun _ _ _ => false, fun _ _ => false⟩
def data : GInput p where
  known := req
  future := fun _ => req
  member := fun _ _ => false
  limited := fun _ _ => true
  throughput := fun _ _ => 1
  freeRows := fun _ => 0
  capacity := fun _ => 0
  inventory := fun _ => 0
  buildCost := fun _ => 0
  alpha := 0
def plan : GPlan p where
  build := fun _ => 0
  known := alloc
  future := fun _ => alloc
  freeRows := fun _ => 0
  inventory := fun _ => 0
  throughput := fun _ _ => 1
  scenarioCost := fun _ => 0
  excess := fun _ => 0
  threshold := 0
  tailCost := 0
theorem accepted : (gold p).accepts data := by
  exact ⟨le_rfl, Nat.zero_lt_succ _, le_rfl, zero_lt_one,
    fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
end OrtopiaQuota
"""
_PROBE = r"""  | ortopia_try 450000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold OrtopiaQuota.p) (b := submitted OrtopiaQuota.p)
      OrtopiaQuota.data OrtopiaQuota.plan OrtopiaQuota.accepted ?_ ?_ (h OrtopiaQuota.p)
    · simp [submitted, OrtopiaQuota.data, OrtopiaQuota.plan, OrtopiaQuota.p,
        OrtopiaQuota.alloc, OrtopiaQuota.req, L, S, G, T, O, Fin.forall_fin_succ, Fin.sum_univ_succ]
    · rintro ⟨y,hy,hp,_⟩
      change y = OrtopiaQuota.plan at hp
      subst y
      have forced := (hy.2.2.2.1 (0 : Fin 1) (0 : Fin 1)).2
      change (1 : ℝ) = 0 at forced
      exact one_ne_zero forced
"""


def alternatives(pid):
    if pid == "P0058":
        return (), _FIXTURE, _PROBE
    return (), "", ""

