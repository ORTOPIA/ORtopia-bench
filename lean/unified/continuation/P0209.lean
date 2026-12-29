import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.Ring

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false

open WholeReference
open scoped BigOperators

noncomputable section

-- Regrouping finite sums also covers artificial inputs with empty index sets.
private theorem p209Group {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (idx : α → β) (amount : α → ℝ) (weight : β → ℝ) :
    (∑ b, weight b * (∑ a, if idx a = b then amount a else 0)) =
      ∑ a, weight (idx a) * amount a := by
  have expand (b : β) (s : Finset α) :
      weight b * (∑ a in s, if idx a = b then amount a else 0) =
        ∑ a in s, if idx a = b then weight b * amount a else 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]
      by_cases e : idx a = b <;> simp [e]
  calc
    _ = ∑ b, ∑ a, if idx a = b then weight b * amount a else 0 :=
      Finset.sum_congr rfl (fun b _ => expand b Finset.univ)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp

private theorem p209Fast {p : Parameter} (d : Input p) (x : Decision p) :
    (∑ g, if d.slow g then 0 else forGen d g x.bidSurplus + x.offerSurplus g) =
      (∑ i, if d.slow (d.owner i) = false then x.bidSurplus i else 0) +
      (∑ g, if d.slow g = false then x.offerSurplus g else 0) := by
  let w : Gen p → ℝ := fun g => if d.slow g = false then 1 else 0
  calc
    _ = (∑ g, w g * forGen d g x.bidSurplus) +
        (∑ g, if d.slow g = false then x.offerSurplus g else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g _
      cases hg : d.slow g <;> simp [w, hg]
    _ = _ := by
      have h :
          (∑ g, w g * forGen d g x.bidSurplus) =
            ∑ i, w (d.owner i) * x.bidSurplus i :=
        p209Group d.owner x.bidSurplus w
      rw [h]
      refine congrArg
        (fun t : ℝ => t + (∑ g, if d.slow g = false then x.offerSurplus g else 0)) ?_
      apply Finset.sum_congr rfl
      intro i _
      cases hi : d.slow (d.owner i) <;> simp [w, hi]

private theorem p209Sub (a b c : ℝ) : a - (b + c) = a - b - c := by
  ring

private theorem p209Support {p : Parameter} (d : Input p) (x : Decision p)
    (s : Gen p → ℝ)
    (hs : ∀ g, d.slow g = true → s g = x.genSurplus g) :
    pricingSupport d x ↔
      objective d x ≤
        (∑ z, x.price z *
          (∑ c, if d.zone (d.consumerNode c) = z then d.demand c else 0)) +
        (∑ r, d.reserveVolume r * x.reservePrice r) -
        ((∑ g, if d.slow g then s g else 0) -
         (∑ i, if d.slow (d.owner i) = false then x.bidSurplus i else 0) -
         (∑ g, if d.slow g = false then x.offerSurplus g else 0) +
         (∑ g, d.totalPower g * x.capacityDual g) +
         (∑ c, x.consumerSurplus c) +
         (∑ r, x.reserveSurplus r) +
         (∑ f, d.facetBound f * x.facetDual f)) := by
  have he :
      (∑ z, x.price z *
        (∑ c, if d.zone (d.consumerNode c) = z then d.demand c else 0)) =
        ∑ c, x.price (d.zone (d.consumerNode c)) * d.demand c :=
    p209Group (fun c : Consumer p => d.zone (d.consumerNode c)) d.demand x.price
  have hslow :
      (∑ g, if d.slow g then s g else 0) =
        ∑ g, if d.slow g then x.genSurplus g else 0 := by
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : d.slow g = true
    · rw [if_pos hg, if_pos hg, hs g hg]
    · rw [if_neg hg, if_neg hg]
  simp only [pricingSupport, he, hslow, p209Fast d x, p209Sub]

private theorem p209Branch (c : Prop) [std : Decidable c]
    (alt : Decidable c) (a : ℝ) :
    @ite ℝ c alt a ((0 : ℝ) / 1) = @ite ℝ c std a 0 := by
  rw [Subsingleton.elim alt std, div_one]

private theorem p209True {b : Bool} {A B : Prop} (hb : b = true)
    (h : if b then A else B) : A := by
  simpa [hb] using h

private theorem p209False {b : Bool} {A B : Prop} (hb : b = false)
    (h : if b then A else B) : B := by
  simpa [hb] using h

private def p209Pack {p : Parameter} (d : Input p) (x : Decision p)
    (s : Gen p → ℝ) : (submitted p).Raw d :=
  (x.toPlan,
    ((x.balanceDual, x.facetDual), (x.capacityDual, x.bidSurplus)),
    (x.offerSurplus, s), (x.consumerSurplus, x.reserveSurplus))

private def p209Unpack {p : Parameter} (d : Input p)
    (y : (submitted p).Raw d) : Decision p where
  toPlan := y.1
  genSurplus := y.2.2.1.2
  bidSurplus := y.2.1.2.2
  offerSurplus := y.2.2.1.1
  capacityDual := y.2.1.2.1
  consumerSurplus := y.2.2.2.1
  reserveSurplus := y.2.2.2.2
  facetDual := y.2.1.1.2
  balanceDual := y.2.1.1.1

private theorem p209Value {p : Parameter} (d : Input p) (x : Decision p)
    (s : Gen p → ℝ) :
    (submitted p).value d (p209Pack d x s) = objective d x := by
  simp only [submitted, p209Pack, p209Branch]
  simp only [div_one, objective, bit]

private theorem p209Feasible {p : Parameter} (d : Input p) (x : Decision p)
    (s : Gen p → ℝ)
    (hs : ∀ g, d.slow g = true → s g = x.genSurplus g)
    (hf : ∀ g, d.slow g = false → s g = 0)
    (hn : ∀ g, d.slow g = false → 0 ≤ x.genSurplus g) :
    feasible d x ↔ (submitted p).feasible d (p209Pack d x s) := by
  simp only [submitted, p209Pack, p209Branch]
  simp only [div_one]
  constructor
  · rintro ⟨hG, hB, hC, hR, hZ, hSum, hF, hS⟩
    have slowFields (g : Gen p) (hg : d.slow g = true) :=
      p209True hg (hG g).2.2.2.2.2
    have fastFields (g : Gen p) (hg : d.slow g = false) :=
      p209False hg (hG g).2.2.2.2.2
    refine ⟨fun g hg => ⟨(fastFields g hg).1, hf g hg⟩,
      ⟨fun i => (hB i).1, fun g => (hG g).1⟩,
      ?_, ?_,
      fun g hg => ⟨(hG g).1, (slowFields g hg).1⟩,
      fun g hg => ⟨(hG g).1, (fastFields g hg).2.1⟩,
      ⟨fun c => ⟨(hC c).1, (hC c).2.1⟩,
       fun r => ⟨(hR r).1, (hR r).2.1⟩⟩,
      ⟨fun r => ⟨(hR r).2.2.1, (hR r).2.2.2.1⟩,
       fun f => (hF f).1,
       fun g => ⟨(hG g).2.2.1, (hG g).2.1, fun hg => by
         rw [hs g hg]
         exact (hG g).2.2.2.1⟩,
       fun i => (hB i).2.2.1,
       fun c => (hC c).2.2.1⟩,
      ?_,
      fun g hg => (fastFields g hg).2.2,
      fun r => (hR r).2.2.2.2.1,
      fun z => (hZ z).1,
      hSum,
      fun f => (hF f).2,
      fun i => (hB i).2.2.2,
      fun g => (hG g).2.2.2.2.1,
      ?_,
      fun c => (hC c).2.2.2,
      fun r => (hR r).2.2.2.2.2,
      fun z => (hZ z).2,
      (p209Support d x s hs).mp hS⟩
    · rintro i g ⟨hg, ho⟩
      subst g
      have h := (hB i).2.1
      rw [if_pos hg] at h
      exact ⟨(hB i).1, h⟩
    · rintro i g ⟨hg, ho⟩
      subst g
      have h := (hB i).2.1
      rw [if_neg (show d.slow (d.owner i) ≠ true by simp [hg])] at h
      exact ⟨(hB i).1, h⟩
    · intro g hg
      rw [add_assoc]
      exact (slowFields g hg).2.1
    · intro g hg
      rw [hs g hg]
      exact (slowFields g hg).2.2
  · rintro ⟨hFast, ⟨hProd, hOff⟩, hBS, hBF, hOS, hOF,
      ⟨hD, hR⟩, ⟨hRP, hFD, hGD, hBD, hCD⟩,
      hCS, hCF, hRV, hNet, hSum, hFB, hBP, hOP, hGP, hCP, hRS, hZ, hS⟩
    refine ⟨?_, ?_,
      fun c => ⟨(hD c).1, (hD c).2, hCD c, hCP c⟩,
      fun r => ⟨(hR r).1, (hR r).2, (hRP r).1, (hRP r).2, hRV r, hRS r⟩,
      fun z => ⟨hNet z, hZ z⟩,
      hSum,
      fun f => ⟨hFD f, hFB f⟩,
      (p209Support d x s hs).mpr hS⟩
    · intro g
      refine ⟨hOff g, (hGD g).2.1, (hGD g).1, ?_, hOP g, ?_⟩
      · cases hg : d.slow g with
        | false => exact hn g hg
        | true =>
          have h := (hGD g).2.2 hg
          rw [hs g hg] at h
          exact h
      · cases hg : d.slow g with
        | false =>
          exact ⟨(hFast g hg).1, (hOF g hg).2, hCF g hg⟩
        | true =>
          have hcap := hCS g hg
          rw [add_assoc] at hcap
          have hsur := hGP g hg
          rw [hs g hg] at hsur
          exact ⟨(hOS g hg).2, hcap, hsur⟩
    · intro i
      refine ⟨hProd i, ?_, hBD i, hBP i⟩
      cases hg : d.slow (d.owner i) with
      | false => exact (hBF i (d.owner i) ⟨hg, rfl⟩).2
      | true => exact (hBS i (d.owner i) ⟨hg, rfl⟩).2

end

-- Fast-generator surplus is unused in the reference, so the forward lift sets it to zero.
theorem verified : ∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d _ x hx
    change Decision p at x
    change feasible d x at hx
    let s : Gen p → ℝ := fun g => if d.slow g then x.genSurplus g else 0
    have hs : ∀ g, d.slow g = true → s g = x.genSurplus g := by
      intro g hg
      simp [s, hg]
    have hf : ∀ g, d.slow g = false → s g = 0 := by
      intro g hg
      simp [s, hg]
    have hn : ∀ g, d.slow g = false → 0 ≤ x.genSurplus g :=
      fun g _ => (hx.1 g).2.2.2.1
    exact ⟨p209Pack d x s, (p209Feasible d x s hs hf hn).mp hx,
      rfl, p209Value d x s⟩
  · intro d _ y hy
    let x : Decision p := p209Unpack d y
    have hf : ∀ g, d.slow g = false → x.genSurplus g = 0 := by
      intro g hg
      exact ((hy.1 g hg).2).trans (div_one (0 : ℝ))
    have hn : ∀ g, d.slow g = false → 0 ≤ x.genSurplus g :=
      fun g hg => le_of_eq (hf g hg).symm
    have hx : feasible d x :=
      (p209Feasible d x x.genSurplus (fun _ _ => rfl) hf hn).mpr hy
    exact ⟨x, hx, rfl, (p209Value d x x.genSurplus).symm⟩

#print axioms verified
