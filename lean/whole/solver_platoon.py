"""Recover both components of an integrated control trajectory.

The accumulated velocity uses a prefix sum. A triangular sum integrates
it once more for the position. The unique lift preserves robust tube
constraints for every disturbance. Use the input laws for positive beta
and weights to rewrite the signed exponent and square roots.
"""


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Data.Real.Sqrt",
           "Mathlib.Tactic.Ring", "Mathlib.Tactic.NormNum")


def applicable(reference, compiled):
    return (compiled.get("observe") == "x"
            and all(t in reference for t in ("structure Decision", "def error ", "def coupled ",
                                            "def quad ", "x.state", "x.u", "d.nearest"))
            and all(t in compiled.get("feasible", "") for t in
                    (".actualState", ".disturbanceGain", ".sentSliding", ".beta", ".current"))
            and all(t in compiled.get("value", "") for t in ("Real.sqrt", "abs", ".force", ".sliding")))


def source(reference, compiled):
    return _SOURCE


# The signed power and square-root identities follow the Sliding lemmas
# in unified/routes. The state here has to be reconstructed from u alone.
_SOURCE = """open WholeReference
open scoped BigOperators
namespace DoubleStep

private def acc {n} (u : Fin n → ℝ) (t : ℕ) := ∑ j, if j.val < t then u j else 0
private def dist {n} (u : Fin n → ℝ) (t : ℕ) :=
  ∑ j : Fin n, if j.val < t then ((t:ℝ)-1-j.val)*u j else 0

private theorem accNext {n} (u : Fin n → ℝ) (i : Fin n) :
    acc u (i.val+1) = acc u i.val + u i := by
  have e : u i = ∑ j : Fin n, if j.val = i.val then u j else 0 := by simp [Fin.val_inj]
  unfold acc
  rw [e, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> first | omega | ring

private theorem distNext {n} (u : Fin n → ℝ) (i : Fin n) :
    dist u (i.val+1) = dist u i.val + acc u i.val := by
  unfold dist acc
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Nat.cast_add, Nat.cast_one]
  by_cases e : j.val = i.val
  · simp [e]
  · split_ifs <;> first | omega | ring

variable {p : GParam} (d : GInput p) (u : GPlan p)
def lift : Decision p := ⟨u,fun t i => if i = 0 then
    d.current 0 + d.dt*(t.val:ℝ)*d.current 1 + d.dt*d.dt*dist u t.val
    else d.current 1 + d.dt*acc u t.val⟩

private theorem extState (a b : State) (h : a 0 = b 0) (g : a 1 = b 1) : a = b := by
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> assumption

private theorem init : (lift d u).state 0 = d.current := by
  apply extState <;> simp [lift,acc,dist]

private theorem motion (t : Step p) :
    (lift d u).state t.succ 0 = (lift d u).state t.castSucc 0 + d.dt*(lift d u).state t.castSucc 1 ∧
    (lift d u).state t.succ 1 = (lift d u).state t.castSucc 1 + d.dt*u t := by
  simp [lift,distNext,accNext]
  constructor <;> ring

private theorem uniq (x : Decision p) (hx : (gold p).feasible d x) : x = lift d x.u := by
  have agree (n : ℕ) (hn : n < p.horizon+1) :
      x.state ⟨n,hn⟩ = (lift d x.u).state ⟨n,hn⟩ := by
    induction n with
    | zero => exact hx.1.trans (init d x.u).symm
    | succ n ih =>
      let t : Step p := ⟨n,by omega⟩
      have e : x.state t.castSucc = (lift d x.u).state t.castSucc := ih (by omega)
      have r := hx.2.1 t
      have m := motion d x.u t
      exact extState _ _ (r.1.trans (by rw [e]; exact m.1.symm))
        (r.2.1.trans (by rw [e]; exact m.2.symm))
  have h : x.state = (lift d x.u).state := funext fun i => agree i.val i.isLt
  exact congrArg (Decision.mk x.u) h

private theorem tailZero {n : ℕ} (f : Fin (n+1) → ℝ) :
    (∑ t : Fin (n+1), if t.val < n then f t else 0) = ∑ t : Fin n, f t.castSucc := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.isLt]
end DoubleStep
open DoubleStep
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 2100000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (u : GPlan p), (gold p).accepts d →
        ((gold p).feasible d (lift d u) ↔ (submitted p).feasible d u))
        (cost : ∀ d (u : GPlan p), (gold p).accepts d →
          (gold p).value d (lift d u) = (submitted p).value d u) => ?_) ?rows ?cost
    case rows =>
      intro d u hd
      have hb := hd.2.2.2.2.2.2.2.2.1
      dsimp only [submitted]
      constructor
      · rintro ⟨_,m,s,l⟩
        refine ⟨?_,s,fun t z h e b => (m t).2.2 z h e b.1 b.2⟩
        intro t e
        have ht : t = Fin.last p.horizon := Fin.ext e
        subst t
        simp only [coupled,zpow_sub₀ hb.ne',zpow_natCast] at l
        exact l
      · rintro ⟨l,s,g⟩
        refine ⟨init d u,fun t => ⟨(motion d u t).1,(motion d u t).2,
          fun z h e a b => g t z h e ⟨a,b⟩⟩,s,?_⟩
        simp only [coupled,zpow_sub₀ hb.ne',zpow_natCast]
        exact l (Fin.last _) rfl
    case cost =>
      intro d u hd
      obtain ⟨_,_,_,_,_,_,_,_,hb,_,_,hf,hs,_⟩ := hd
      dsimp only [gold,WholeReference.model,submitted]
      simp only [tailZero,Real.sqrt_mul hf.le,Real.sqrt_mul hs.le,Real.sqrt_sq_eq_abs,
        Finset.sum_add_distrib,coupled,WholeReference.error,zpow_sub₀ hb.ne',zpow_natCast]
      all_goals rfl
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x h
      have e := uniq d x h
      refine ⟨x.u,(rows d x.u hd).mp ?_,rfl,?_⟩
      · exact e ▸ h
      · exact (cost d x.u hd).symm.trans (congrArg ((gold p).value d) e.symm)
    · intro d hd u h
      exact ⟨lift d u,(rows d u hd).mpr h,rfl,cost d u hd⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
