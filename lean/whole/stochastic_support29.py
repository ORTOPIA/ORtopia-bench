"""Replay case reductions against the live submission, independently of search.

This proof can only certify partial coverage, never an overall verdict.
A different submission representation may not support the lemma. Fall
back to the original probes when any step of the replay fails.
"""
from whole import admissible29, stochastic_clock29, stochastic_flow29, stochastic_empty29

_NATURAL_SUPPORT = r"""
namespace Nondegenerate
open WholeReference
open scoped BigOperators

/-- At any nonempty source the count at time one has every natural
number in its image.  This conclusion uses the law, not the shape of a probe. -/
theorem full_range (p : Parameter) (d : Input p) (hd : (gold p).accepts d)
    (s : Source p) : Function.Surjective (fun w => d.counts s w 1) := by
  intro m
  have law := hd.2.2.2.2.2.2.2.2
  have beginZero := law.2.2.2.2.1
  have increments := law.2.2.2.2.2
  let t : Fin 2 → ℝ := fun i => (i.val : ℝ)
  have mt : Monotone t := by
    intro a b ab
    exact Nat.cast_le.mpr (Fin.le_def.mp ab)
  have h := increments s 1 t (fun _ => m) (by simp [t]) mt
  by_contra no
  have empty : {w | ∀ k : Fin 1, d.counts s w (t k.succ) =
      d.counts s w (t k.castSucc) + m} = ∅ := by
    ext w
    constructor
    · intro hw
      apply False.elim
      apply no
      refine ⟨w,?_⟩
      have at_zero : t (0 : Fin 1).castSucc = 0 := by simp [t]
      have at_one : t (0 : Fin 1).succ = 1 := by simp [t]
      simpa only [at_zero, at_one, (beginZero s w).1, zero_add] using hw 0
    · exact False.elim
  change (d.law {w | ∀ k : Fin 1, d.counts s w (t k.succ) =
      d.counts s w (t k.castSucc) + m}).toReal = _ at h
  rw [empty, MeasureTheory.measure_empty, Fintype.prod_unique] at h
  have z : ENNReal.toReal 0 = 0 := by simp
  rw [z] at h
  refine (ne_of_gt ?_) h.symm
  apply div_pos
  · apply mul_pos (Real.exp_pos _)
    apply pow_pos
    change (0 : ℝ) < ((1:Nat):ℝ) - ((0:Nat):ℝ)
    norm_num
  · exact Nat.cast_pos.mpr (Nat.factorial_pos m)

theorem noFiniteLaw (p : Parameter) (d : Input p) (hd : (gold p).accepts d)
    [Finite p.Sample] (s : Source p) : False :=
  by
    haveI : Finite ℕ := Finite.of_surjective _ (full_range p d hd s)
    exact not_finite ℕ
end Nondegenerate
namespace Support
open WholeReference MeasureTheory Filter
open scoped BigOperators

theorem atomBound (p : Parameter) (d : Input p) (hd : (gold p).accepts d)
    (s : Source p) (w : p.Sample) (n : ℕ) :
    (d.law {w}).toReal ≤ Real.exp (-1) ^ n := by
  have law := hd.2.2.2.2.2.2.2.2
  haveI : IsProbabilityMeasure d.law := law.1
  have increments := law.2.2.2.2.2
  let t : Fin (n+1) → ℝ := fun i => (i.val : ℝ)
  have mt : Monotone t := by
    intro a b ab
    exact Nat.cast_le.mpr (Fin.le_def.mp ab)
  let c : Fin n → Nat := fun k => d.counts s w (t k.succ) - d.counts s w (t k.castSucc)
  have h := increments s n t c (by simp [t]) mt
  have sub : ({w} : Set p.Sample) ⊆ {ω | ∀ k : Fin n,
      d.counts s ω (t k.succ) = d.counts s ω (t k.castSucc)+c k} := by
    intro a ha k
    have eq : a = w := ha
    subst a
    have le : d.counts s w (t k.castSucc) ≤ d.counts s w (t k.succ) :=
      (law.2.2.2.2.1 s w).2.1 _ _ (Nat.cast_nonneg _) (mt (Fin.le_def.mpr (Nat.le_succ _)))
    exact (Nat.add_sub_of_le le).symm
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono sub)) ?_
  rw [h]
  have ht (k : Fin n) : t k.succ - t k.castSucc = 1 := by simp [t]
  simp only [ht, one_pow, mul_one]
  have pos (k : Fin n) : (1 : ℝ) ≤ (Nat.factorial (c k) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (c k)
  calc
    _ ≤ ∏ _k : Fin n, Real.exp (-1) := by
        apply Finset.prod_le_prod
        · exact fun k _ => div_nonneg (Real.exp_pos _).le (zero_le_one.trans (pos k))
        · exact fun k _ => div_le_self (Real.exp_pos _).le (pos k)
    _ = _ := by simp

theorem noAtoms (p : Parameter) (d : Input p) (hd : (gold p).accepts d)
    (s : Source p) (w : p.Sample) : d.law {w} = 0 := by
  haveI : IsProbabilityMeasure d.law := hd.2.2.2.2.2.2.2.2.1
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))
  have le := ge_of_tendsto ht (Filter.eventually_of_forall (atomBound p d hd s w))
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm le ENNReal.toReal_nonneg)
    |>.resolve_right (measure_ne_top _ _)

theorem notCountable (p : Parameter) (d : Input p) (hd : (gold p).accepts d)
    (s : Source p) [Countable p.Sample] : False := by
  haveI : IsProbabilityMeasure d.law := hd.2.2.2.2.2.2.2.2.1
  have zero := measure_iUnion_null (noAtoms p d hd s)
  have all : (⋃ w : p.Sample, ({w} : Set p.Sample)) = Set.univ := by ext; simp
  rw [all, measure_univ] at zero
  exact one_ne_zero zero
end Support
namespace Support
open WholeReference

theorem countableModels (p : GParam) [Countable p.Sample] :
    PlanGraph.Equivalent (gold p) (submitted p) := by
  by_cases h : p.drivers = 0
  · exact StochasticEmpty.emptyDrivers p h
  · exact ⟨rfl,fun d hd => (notCountable p d hd (.inl (⟨0,Nat.pos_of_ne_zero h⟩,false))).elim⟩

theorem reduceProblem :
    (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) ↔
      (∀ p : GParam, 0 < p.drivers → ¬Countable p.Sample →
          PlanGraph.Equivalent (gold p) (submitted p)) := by
  constructor
  · exact fun h p _ _ => h p
  · intro h p
    by_cases hz : p.drivers = 0
    · exact StochasticEmpty.emptyDrivers p hz
    by_cases hc : Countable p.Sample
    · exact countableModels p
    exact h p (Nat.pos_of_ne_zero hz) hc
end Support

namespace Support
open WholeReference
open scoped BigOperators
open MeasureTheory StochasticFlow OrtopiaStochasticClock

theorem sameValue {p : GParam} (d : GInput p) (x : Run p) (y : (submitted p).Raw d)
    (policy : x.policy = y.1)
    (equal_counts : ∀ i j ω, x.matched i j ω d.horizon = y.2.2.2 i j ω d.horizon) :
    (gold p).observe d x = (submitted p).observe d y ∧
    (gold p).value d x = (submitted p).value d y :=
  observable d x y policy equal_counts

theorem balanceFromCandidate (p : GParam) (d : GInput p) (y : (submitted p).Raw d)
    (h : (submitted p).feasible d y) (i : I p) (ω : p.Sample) (t : ℝ)
    (lo : 0 ≤ t) (hi : t ≤ d.horizon) :
    y.2.1 i ω t +
      d.counts (.inl (i,true)) ω
        (∫ s in Set.Ioc 0 t, d.exitRate i s*(y.2.1 i ω s:ℝ) ∂StieltjesFunction.id.measure) +
      (∑ j, y.2.2.2 i j ω t) =
      d.initial ω i + d.counts (.inl (i,false)) ω
        (∫ s in Set.Ioc 0 t, d.driverRate i s ∂StieltjesFunction.id.measure) := by
  have out := h.2.2.1 i ω t ⟨lo,hi⟩
  have flow := h.2.2.2.1 i ω t ⟨lo,hi⟩
  have left := counts_eq d (.inl (i,true)) ω (fun s => d.exitRate i s*(y.2.1 i ω s:ℝ)) t
  have right := counts_eq d (.inl (i,false)) ω (d.driverRate i) t
  rw [left,right,← out]
  exact (balance _ _ _ _ (fun j => y.2.2.2 i j ω t)).mp flow

theorem referenceCandidateFlow (p : GParam) (d : GInput p) (x : Run p)
    (h : (gold p).feasible d x) (i : I p) (ω : p.Sample) (t : ℝ)
    (lo : 0 ≤ t) (hi : t ≤ d.horizon) :
    (x.pool i ω t:ℝ) +
     (d.counts (.inl (i,true)) ω (∫ s : ℝ,
      (if s ≥ 0 ∧ s ≤ t then d.exitRate i s*(x.pool i ω s:ℝ) else 0) ∂volume):ℝ) +
     (∑ j, (x.matched i j ω t:ℝ)) =
     (d.initial ω i:ℝ) + (d.counts (.inl (i,false)) ω
       (∫ s : ℝ, (if s ≥ 0 ∧ s ≤ t then d.driverRate i s else 0) ∂volume):ℝ) := by
  apply (balance _ _ _ _ (fun j => x.matched i j ω t)).mpr
  rw [← counts_eq d (.inl (i,true)) ω (fun s => d.exitRate i s*(x.pool i ω s:ℝ)) t,
      ← counts_eq d (.inl (i,false)) ω (d.driverRate i) t]
  exact (h.1.2.1 i ω t lo hi).2
end Support
"""

CLAIMS = ("Support.reduceProblem", "Support.countableModels", "Support.noAtoms",
          "Nondegenerate.noFiniteLaw", "OrtopiaStochasticClock.f8_iff",
          "OrtopiaStochasticClock.reference_implies_f8",
          "OrtopiaStochasticClock.submission_implies_absent", "StochasticFlow.matchCount",
          "Support.balanceFromCandidate", "Support.referenceCandidateFlow", "Support.sameValue")


def partial_source(prefix, gold, seeds):
    # Each parameter selected by the probe generator must be in the proven class.
    params = set()
    for seed in seeds:
        helpers, param, _, _, _ = admissible29.sample("P0019", seed, ("", "", ""))
        if param != "exact dim":
            return None
        decl = next((s for s in helpers.splitlines() if s.startswith("private abbrev dim : GParam := ")), None)
        if not decl:
            return None
        params.add(decl.split(" := ", 1)[1])
    imported = (*stochastic_clock29.IMPORTS, *stochastic_flow29.IMPORTS, "Mathlib.Tactic.NormNum")
    src = "".join(f"import {m}\n" for m in dict.fromkeys(imported)) + prefix
    src += f"def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := {gold}\n"
    src += stochastic_empty29.HELPERS + stochastic_clock29.HELPERS + stochastic_flow29.HELPERS + _NATURAL_SUPPORT
    names = list(CLAIMS)
    for n, param in enumerate(sorted(params)):
        name = f"supportProbe{n}"
        src += f"abbrev supportDim{n} : GParam := {param}\n"
        src += f"theorem {name} : PlanGraph.Equivalent (gold supportDim{n}) (submitted supportDim{n}) := by\n"
        src += f"  haveI : Countable supportDim{n}.Sample := by change Countable _; infer_instance\n"
        src += f"  exact Support.countableModels supportDim{n}\n"
        names.append(name)
    return src + "end\n" + "".join(f"#print axioms {n}\n" for n in names), names

