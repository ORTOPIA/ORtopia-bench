import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.IntermediateValue
open Set
noncomputable section
namespace Search504

-- Arbitrary sample path and job class. N=q+E, D=S(T), V is the service clock.
-- Only the following projections of queue_balance, queue_boundaries and
-- allocation_paths are used. The lemma needs no extra restriction on other classes.
structure Path where
  N : ℝ → ℕ
  D : ℝ → ℕ
  V : ℕ → ℝ
  T : ℝ → ℝ
  arrived : MonotoneOn N (Ici 0)
  count : ∀ t, 0 ≤ t → D t ≤ N t
  clock : StrictMono V
  v0 : V 0 = 0
  t0 : T 0 = 0
  smooth : ContinuousOn T (Ici 0)
  allocate : MonotoneOn T (Ici 0)
  lower : ∀ t, 0 ≤ t → V (D t) ≤ T t
  upper : ∀ t, 0 ≤ t → T t < V (D t+1)

variable (p : Path)
def fifo := ∀ t, 0 ≤ t → p.T t ≤ p.V (p.N t)
-- If empty at s, and no job has arrived by t after s, no head can be served.
def noPhantom := ∀ s t, 0 ≤ s → s ≤ t → p.D s = p.N s → p.N s = p.N t → p.T s = p.T t

theorem fifo_characterization : fifo p ↔ noPhantom p := by
  constructor
  · intro h s t hs hst hempty hsame
    have ht := hs.trans hst
    have lo := p.lower s hs
    rw [hempty,hsame] at lo
    exact le_antisymm (p.allocate hs ht hst) ((h t ht).trans lo)
  intro h t ht
  by_contra hbad
  have hgt := lt_of_not_ge hbad
  have hcont : ContinuousOn p.T (Icc 0 t) :=
    p.smooth.mono (fun _ hu => hu.1)
  have h0 : p.T 0 ≤ p.V (p.N t) := by
    rw [p.t0, ← p.v0]
    exact p.clock.monotone (Nat.zero_le _)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht hcont ⟨h0,hgt.le⟩
  have hst := hs.2
  have hs0 := hs.1
  have hns := p.arrived hs0 ht hst
  have hds := p.count s hs0
  have hge : p.N t ≤ p.D s := by
    have hu := p.upper s hs0
    rw [he] at hu
    exact Nat.le_of_lt_succ (p.clock.lt_iff_lt.mp hu)
  have hn := h s t hs0 hst (by omega) (by omega)
  rw [← hn, he] at hgt
  exact lt_irrefl _ hgt

-- In particular one cannot buy any part of the first job before its arrival.
theorem before_first (h : noPhantom p) (t : ℝ) (ht : 0 ≤ t) (hn : p.N t = 0) :
    p.T t = 0 := by
  have hu := (fifo_characterization p).2 h t ht
  rw [hn, p.v0] at hu
  have hl := p.allocate (show (0:ℝ) ∈ Ici (0:ℝ) from le_refl (0:ℝ)) ht ht
  rw [p.t0] at hl
  exact le_antisymm hu hl

#print axioms fifo_characterization
#print axioms before_first
end Search504
