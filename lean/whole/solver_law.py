"""Transfer a finite rational process to zero-padded streams.

Reindex each nonnegative sum using a support-preserving injection. Prove
that conditioning on positive mass loses no equations, then transport the
whole set of attainable expected costs before taking its supremum. This
uses arbitrary countable support without truncating the horizon or the law.
"""
import re

from whole import solver_inputs


IMPORTS = ("Mathlib.Topology.Algebra.InfiniteSum.Real", "Mathlib.Data.Real.Archimedean",
           "Mathlib.Algebra.BigOperators.Fin")


def _fields(reference, compiled):
    value = compiled.get("value", "")
    if (compiled.get("raw_type") not in ("(GPlan p)", "(WholeReference.Plan p)")
            or compiled.get("observe") != "x" or "sSup" not in value or "tsum" not in value
            or "Finset" not in reference or "sSup" not in reference or "max " not in reference):
        return None
    params = solver_inputs._fields(reference, "Parameter", "p")
    data = solver_inputs._fields(reference, "Input", "d")
    if ([f.result for f in params] != ["Nat", "ℚ"] or [f.result for f in data] != ["ℚ"] * 3
            or any(f.args or not re.fullmatch(r"[pd]\.[A-Za-z][A-Za-z0-9_]*", f.name)
                   for f in params + data)):
        return None
    return {"p.precedingPeriods": params[0].name, "p.upper": params[1].name,
            "d.mean": data[1].name, "d.backorder": data[2].name}


def applicable(reference, compiled):
    return _fields(reference, compiled) is not None


def source(reference, compiled):
    # Positions are a proposal only. The guards in finding require both
    # imported models to instantiate the corresponding normal forms.
    fields = _fields(reference, compiled)
    if not fields:
        raise ValueError("expected a bounded rational policy and a stream objective")
    return re.sub(r"\b(?:p\.(?:precedingPeriods|upper)|d\.(?:mean|backorder))\b",
                  lambda m: fields[m[0]], _PROOF)


_PROOF = """
open scoped BigOperators
namespace Lift
variable {p : GParam}
-- Internal normal forms for a bounded rational process. The last step
-- compares the actual imported definitions at the kernel level.
abbrev Period (p : GParam) := Fin (p.precedingPeriods + 1)
abbrev Demand (p : GParam) := {z : ℚ // 0 ≤ z ∧ z ≤ p.upper}
abbrev Path (p : GParam) := Period p → Demand p
abbrev History {p : GParam} (t : Period p) := Fin t.val → Demand p
def prefixOf (w : Path p) (t : Period p) : History t :=
  fun j => w ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩
def massSum {ι : Type} (g : ι → ℝ) : ℝ := sSup {z | ∃ S : Finset ι, z = ∑ w in S, g w}
def law (d : GInput p) (f : Path p → ℝ) :=
  (∀ w, 0 ≤ f w) ∧ (∀ S : Finset (Path p), (∑ w in S, f w) ≤ 1) ∧ massSum f = 1 ∧
  (∀ t, massSum (fun w => f w * ((w t).val : ℝ)) = (d.mean : ℝ)) ∧
  ∀ s t : Period p, s.val + 1 = t.val → ∀ a : History t,
    massSum (fun w => if prefixOf w t = a then f w * ((w t).val : ℝ) else 0) =
    massSum (fun w => if prefixOf w t = a then f w * ((w s).val : ℝ) else 0)
def pathCost (d : GInput p) (x : GPlan p) (w : Path p) : ℝ :=
  ∑ t : Period p, let q := x t (prefixOf w t)
                  ((d.backorder * max ((w t).val - q) 0 + max (q - (w t).val) 0 : ℚ) : ℝ)

abbrev Stream (p : GParam) := ℕ → Demand p
def clip (u : Stream p) : Path p := fun i => u i.val
def pad (hp : 0 < p.upper) (w : Path p) : Stream p :=
  fun i => if h : i < p.precedingPeriods+1 then w ⟨i,h⟩ else ⟨0, le_rfl, hp.le⟩
theorem get (hp : 0 < p.upper) (w : Path p) (i : Period p) : pad hp w i.val = w i := dif_pos i.isLt
theorem restore (hp : 0 < p.upper) (w : Path p) : clip (pad hp w) = w := funext (get hp w)
def bad (u : Stream p) := ∃ i, p.precedingPeriods+1 ≤ i ∧ (u i).val ≠ 0
theorem ok (hp : 0 < p.upper) (w : Path p) : ¬bad (pad hp w) := by
  rintro ⟨i,hi,h⟩
  exact h (by simp [pad, Nat.not_lt.mpr hi])
theorem reconstruct (hp : 0 < p.upper) (u : Stream p) (hu : ¬bad u) : pad hp (clip u) = u := by
  funext i
  by_cases h : i < p.precedingPeriods+1
  · exact dif_pos h
  · rw [pad, dif_neg h]
    apply Subtype.ext
    exact (not_not.mp (fun hn => hu ⟨i,Nat.le_of_not_lt h,hn⟩)).symm

-- For unbounded partial sums both real-valued definitions return zero.
theorem partialSum {ι : Type} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    massSum f = ∑' i, f i := by
  unfold massSum
  by_cases h : Summable f
  · have eq : {z | ∃ S : Finset ι, z = ∑ w in S, f w} =
        Set.range (fun S : Finset ι => ∑ w in S, f w) := by ext; simp [Set.mem_range, eq_comm]
    rw [eq]
    exact (isLUB_hasSum hf h.hasSum).csSup_eq (Set.range_nonempty _)
  · rw [tsum_eq_zero_of_not_summable h]
    apply Real.sSup_of_not_bddAbove
    rintro ⟨c,hc⟩
    exact h (summable_of_sum_le (c:=c) hf (fun S => hc ⟨S,rfl⟩))

variable (hp : 0 < p.upper) (m : Path p → ℝ) (M : Stream p → ℝ)
def linked (hp : 0 < p.upper) (m : Path p → ℝ) (M : Stream p → ℝ) :=
  (∀ w, M (pad hp w) = m w) ∧ ∀ u, bad u → M u = 0
theorem transport (h : linked hp m M) (f : Path p → ℝ) (g : Stream p → ℝ)
    (hg : ∀ w, g (pad hp w) = f w) (hz : ∀ u, M u = 0 → g u = 0) :
    ∑' w, f w = ∑' u, g u := by
  have hi : Function.Injective (pad hp) := Function.LeftInverse.injective (restore hp)
  refine (tsum_congr (fun w => (hg w).symm)).trans (hi.tsum_eq ?_)
  intro u hu
  exact ⟨clip u,reconstruct hp u (fun b => hu (hz u (h.2 u b)))⟩

def weight (M : Stream p → ℝ) (u : Stream p) (t : Period p) (v : Stream p) :=
  if ∀ i : Fin t.val, v i.val = u i.val then M v else 0
def rate (M : Stream p → ℝ) (u : Stream p) (t : Period p) (v : Stream p) :=
  if ∀ i : Fin t.val, v i.val = u i.val then M v * ((v t.val).val : ℝ) else 0
def cond (M : Stream p → ℝ) := ∀ u : Stream p, ∀ t : Period p, 1 ≤ t.val →
  (∑' v, weight M u t v) > 0 → (∑' v, rate M u t v) =
    ((u (t.val - 1)).val : ℝ) * (∑' v, weight M u t v)
-- Nonnegative summable weights with zero total vanish pointwise.
theorem unguard (hM : ∀ u, 0 ≤ M u) (hs : Summable M) (hc : cond M)
    (u : Stream p) (t : Period p) (ht : 1 ≤ t.val) :
    (∑' v, rate M u t v) = ((u (t.val - 1)).val : ℝ) * (∑' v, weight M u t v) := by
  by_cases h : (∑' v, weight M u t v) > 0
  · exact hc u t ht h
  have nn : ∀ v, 0 ≤ weight M u t v := by intro v; unfold weight; split <;> simp [hM]
  have sm : Summable (weight M u t) := Summable.of_nonneg_of_le nn
    (by intro v; unfold weight; split <;> simp [hM]) hs
  have z (v : Stream p) : weight M u t v = 0 :=
    le_antisymm ((le_tsum sm v (fun j _ => nn j)).trans (not_lt.mp h)) (nn v)
  have zr (v : Stream p) : rate M u t v = 0 := by
    have hv := z v
    unfold weight at hv
    unfold rate
    split
    · rename_i hmatch
      rw [if_pos hmatch] at hv
      rw [hv, zero_mul]
    · rfl
  simp [z,zr]

def hist (u : Stream p) (t : Period p) : History t := fun i => u i.val
theorem sameHist (u : Stream p) (t : Period p) (w : Path p) :
    (∀ i : Fin t.val, pad hp w i.val = u i.val) ↔ prefixOf w t = hist u t := by
  have hh : hist (pad hp w) t = prefixOf w t := by
    funext i
    exact get hp w ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩
  rw [← hh]
  exact ⟨fun h => funext h, fun h => congrFun h⟩

-- On one history, the preceding coordinate is constant.
theorem prefixEquation (h : linked hp m M) (hm : ∀ w, 0 ≤ m w)
    (u : Stream p) (s t : Period p) (hs : s.val + 1 = t.val) :
    (massSum (fun w => if prefixOf w t = hist u t then m w * ((w t).val : ℝ) else 0) =
     massSum (fun w => if prefixOf w t = hist u t then m w * ((w s).val : ℝ) else 0)) ↔
    ((∑' v, rate M u t v) = ((u (t.val - 1)).val : ℝ) * (∑' v, weight M u t v)) := by
  have nn (i : Period p) (w : Path p) : 0 ≤ (if prefixOf w t = hist u t then m w * ((w i).val : ℝ) else 0) := by
    split
    · exact mul_nonneg (hm w) (Rat.cast_nonneg.mpr (w i).property.1)
    · exact le_rfl
  rw [partialSum _ (nn t), partialSum _ (nn s), ← tsum_mul_left]
  apply iff_of_eq
  congr 1
  · apply transport hp m M h
    · intro w
      simp only [rate, sameHist, h.1, get]
    · intro v hv
      simp [rate,hv]
  · apply transport hp m M h
    · intro w
      simp only [weight, sameHist, h.1]
      split
      · rename_i he
        have eq : w s = u s.val := congrFun he ⟨s.val,by omega⟩
        rw [eq, show t.val - 1 = s.val by omega, mul_comm]
      · simp
    · intro v hv
      simp [weight,hv]

def streamLaw (d : GInput p) (M : Stream p → ℝ) :=
  (∀ u, 0 ≤ M u) ∧ (∑' u, M u) = 1 ∧ (∀ u, bad u → M u = 0) ∧
  (∀ t : Period p, (∑' u, M u * ((u t.val).val : ℝ)) = (d.mean : ℝ)) ∧ cond M
theorem streamIff (d : GInput p) (h : linked hp m M) : law d m ↔ streamLaw d M := by
  have mass : (∑' w, m w) = ∑' u, M u := transport hp m M h _ _ (fun w => h.1 w) (fun _ hz => hz)
  have means (hm : ∀ w, 0 ≤ m w) (t : Period p) :
      massSum (fun w => m w * ((w t).val : ℝ)) = ∑' u, M u * ((u t.val).val : ℝ) := by
    rw [partialSum _ (fun w => mul_nonneg (hm w) (Rat.cast_nonneg.mpr (w t).property.1))]
    apply transport hp m M h
    · intro w; rw [h.1, get]
    · intro u hu; rw [hu, zero_mul]
  constructor
  · rintro ⟨hm,_,h1,hmean,hcond⟩
    refine ⟨?_, mass.symm.trans ((partialSum m hm).symm.trans h1), h.2, fun t => (means hm t).symm.trans (hmean t), ?_⟩
    · intro u
      by_cases b : bad u
      · exact le_of_eq (h.2 u b).symm
      · have he := h.1 (clip u)
        rw [reconstruct hp u b] at he
        exact he.symm ▸ hm (clip u)
    · intro u t ht _
      let s : Period p := ⟨t.val - 1, by omega⟩
      have hs : s.val + 1 = t.val := by dsimp [s]; omega
      exact (prefixEquation hp m M h hm u s t hs).mp (hcond s t hs _)
  · rintro ⟨hM,h1,_,hmean,hcond⟩
    have hm (w) : 0 ≤ m w := (h.1 w) ▸ (hM (pad hp w))
    have sm : Summable M := by
      by_contra hns
      have eq := tsum_eq_zero_of_not_summable hns
      exact zero_ne_one (eq.symm.trans h1)
    have sm' : Summable m := by
      by_contra hns
      exact zero_ne_one ((tsum_eq_zero_of_not_summable hns).symm.trans (mass.trans h1))
    refine ⟨hm,?_,(partialSum m hm).trans (mass.trans h1),fun t => (means hm t).trans (hmean t),?_⟩
    · intro S
      exact (sum_le_tsum S (fun i _ => hm i) sm').trans_eq (mass.trans h1)
    · intro s t hs a
      let u : Stream p := fun i => if hi : i < t.val then a ⟨i,hi⟩ else ⟨0,le_rfl,hp.le⟩
      have he : hist u t = a := funext (fun i => dif_pos i.isLt)
      rw [← he]
      exact (prefixEquation hp m M h hm u s t hs).mpr (unguard M hM sm hcond u t (by omega))

def cost (d : GInput p) (x : GPlan p) (u : Stream p) :=
  ∑ i : Period p, ((d.backorder : ℝ) * max (((u i.val).val : ℝ) - (x i (hist u i) : ℝ)) 0 +
    max ((x i (hist u i) : ℝ) - ((u i.val).val : ℝ)) 0)
theorem integral (d : GInput p) (x : GPlan p) (hb : 0 < d.backorder) (hm : ∀ w, 0 ≤ m w)
    (h : linked hp m M) :
    massSum (fun w => m w * pathCost d x w) = ∑' u, M u * cost d x u := by
  have nn (w : Path p) : 0 ≤ m w * pathCost d x w := by
    refine mul_nonneg (hm w) (Finset.sum_nonneg ?_)
    intro i _
    exact Rat.cast_nonneg.mpr (add_nonneg (mul_nonneg hb.le (le_max_right ..)) (le_max_right ..))
  rw [partialSum _ nn]
  apply transport hp m M h
  · intro w
    have eq (i : Period p) : hist (pad hp w) i = prefixOf w i := by
      funext j
      exact get hp w ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
    simp only [h.1, cost, pathCost, eq, get, Rat.cast_add, Rat.cast_mul, Rat.cast_max, Rat.cast_sub, Rat.cast_zero]
  · intro u hu; rw [hu, zero_mul]


end Lift
open Lift

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1800000 =>
    refine (fun (rows : ∀ p (d : GInput p) (x : GPlan p),
        (gold p).feasible d x ↔ (submitted p).feasible d x)
        (value : ∀ p (d : GInput p), (gold p).accepts d → ∀ x : GPlan p,
        (gold p).value d x = (submitted p).value d x) => ?_) ?_ ?_
    · apply Pilot.Finding.equivalent
      intro p
      apply PlanGraph.equivalentOfTransfers
      · rfl
      · exact fun d hd x hx => ⟨x, (rows p d x).mp hx, rfl, (value p d hd x).symm⟩
      · exact fun d hd x hx => ⟨x, (rows p d x).mpr hx, rfl, value p d hd x⟩
    · intro p d x
      dsimp only [gold, WholeReference.model, submitted]
      constructor
      · rintro ⟨bounds,start,next⟩
        refine ⟨?_,bounds,?_⟩
        · intro t h ht
          have eq : t = 0 := Fin.ext ht
          subst t
          exact start h
        · intro w t s hst
          exact sub_nonneg.mpr (next (fun j => w j.val) s t hst)
      · rintro ⟨start,bounds,next⟩
        refine ⟨bounds,fun h => start 0 h rfl,?_⟩
        intro w s t hst
        let y : ℕ → Demand p := fun i => if h : i < p.precedingPeriods+1 then w ⟨i,h⟩ else w 0
        have get (i : Period p) : y i.val = w i := dif_pos i.isLt
        have pref (r : Period p) : (fun i : Fin r.val => y i.val) = prefixOf w r := by
          funext i
          exact get ⟨i.val,Nat.lt_trans i.isLt r.isLt⟩
        have step := sub_nonneg.mp (next y t s hst)
        rw [pref s, pref t, get s] at step
        exact step
    · intro p d hd x
      have hp : 0 < p.upper := hd.1
      have hb : 0 < d.backorder := hd.2.1
      change sSup {z | ∃ m : Path p → ℝ, law d m ∧ z = massSum (fun w => m w * pathCost d x w)} = _
      trans sSup {z | ∃ M : Stream p → ℝ, streamLaw d M ∧ z = ∑' u, M u * cost d x u}
      swap
      · simp only [streamLaw, and_assoc]
        rfl
      apply congrArg sSup
      ext z
      constructor
      · rintro ⟨m,hl,rfl⟩
        let M : Stream p → ℝ := fun u => if bad u then 0 else m (clip u)
        have h : linked hp m M := ⟨fun w => by simp [M,ok,restore],fun u hu => by simp [M,hu]⟩
        exact ⟨M,(streamIff hp m M d h).mp hl, integral hp m M d x hb hl.1 h⟩
      · rintro ⟨M,hl,rfl⟩
        let m : Path p → ℝ := fun w => M (pad hp w)
        have h : linked hp m M := ⟨fun w => rfl,hl.2.2.1⟩
        have hm := (streamIff hp m M d h).mpr hl
        exact ⟨m,hm,(integral hp m M d x hb hm.1 h).symm⟩
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
