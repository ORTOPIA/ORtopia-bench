import Submission
import PlanGraph
import Mathlib.Tactic.FinCases

namespace Coupled
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

variable {p : Parameter} (d : Input p) (u : Plan p)
def run (n : ℕ) : State :=
  Nat.rec (motive := fun _ => State) d.current
    (fun j s i => if i.val = 0 then s 0+d.dt*s 1 else s 1+d.dt*
      (∑ k : Step p, if k.val = j then u k else 0)) n
def lift : Decision p := ⟨u,fun t => run d u t.val⟩
theorem evolve (t : Step p) :
    (lift d u).state t.succ 0 = (lift d u).state t.castSucc 0 +
      d.dt*(lift d u).state t.castSucc 1 ∧
    (lift d u).state t.succ 1 = (lift d u).state t.castSucc 1+d.dt*u t := by
  refine ⟨rfl,?_⟩
  change run d u t.val 1 + d.dt*(∑ k : Step p, if k.val = t.val then u k else 0) = _
  simp only [Fin.val_inj, Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl
theorem uniqueness (x : Decision p) (hx : (model p).feasible d x) :
    x = lift d x.u := by
  have e (n : ℕ) (hn : n < p.horizon+1) :
      x.state ⟨n,hn⟩ = (lift d x.u).state ⟨n,hn⟩ := by
    induction n with
    | zero => exact hx.1
    | succ n ih =>
      let t : Step p := ⟨n,Nat.lt_of_succ_lt_succ hn⟩
      have h := hx.2.1 t
      have g := evolve d x.u t
      have prev : x.state t.castSucc = (lift d x.u).state t.castSucc :=
        ih (Nat.lt_of_succ_lt hn)
      funext i
      fin_cases i
      · exact h.1.trans (by rw [prev]; exact g.1.symm)
      · exact h.2.1.trans (by rw [prev]; exact g.2.symm)
  have hs : x.state = (lift d x.u).state := funext fun t => e t.val t.isLt
  exact congrArg (Decision.mk x.u) hs

theorem admissible (hb : 0 < d.beta) :
    (model p).feasible d (lift d u) ↔ (submitted p).feasible d u := by
  simp only [model,submitted,coupled,error,zpow_sub₀ hb.ne',zpow_natCast,Int.cast_sub,Int.cast_natCast]
  constructor
  · rintro ⟨_,h,s,e⟩
    refine ⟨?_,s,e⟩
    intro t w hw z hz
    rw [add_right_comm]
    exact (h t).2.2 z hz w hw.1 hw.2
  · rintro ⟨h,s,e⟩
    refine ⟨rfl,?_,s,e⟩
    intro t
    refine ⟨(evolve d u t).1,(evolve d u t).2,?_⟩
    intro z hz w hw hw'
    rw [add_right_comm]
    exact h t w ⟨hw,hw'⟩ z hz
theorem value (hb : 0 < d.beta) (hs : 0 < d.sliding) (hf : 0 < d.force) :
    (model p).value d (lift d u) = (submitted p).value d u := by
  simp only [model,submitted,coupled,error,zpow_sub₀ hb.ne',zpow_natCast,Int.cast_sub,
    Int.cast_natCast,Real.sqrt_mul hs.le,Real.sqrt_mul hf.le,Real.sqrt_sq_eq_abs]
  rfl
end
end Coupled
open Coupled
theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine ⟨rfl,?_⟩
  intro d hd plan v
  have hb := hd.2.2.2.2.2.2.2.2.1
  have hf := hd.2.2.2.2.2.2.2.2.2.2.2.1
  have hs := hd.2.2.2.2.2.2.2.2.2.2.2.2.1
  constructor
  · rintro ⟨x,hx,hp,hv⟩
    have eq := uniqueness d x hx
    refine ⟨x.u,(admissible d x.u hb).mp ?_,hp,(value d x.u hb hs hf).symm.trans ?_⟩
    · rw [← eq]
      exact hx
    · rw [← eq]
      exact hv
  · rintro ⟨u,hu,hp,hv⟩
    exact ⟨lift d u,(admissible d u hb).mpr hu,hp,(value d u hb hs hf).trans hv⟩
#print axioms verified
