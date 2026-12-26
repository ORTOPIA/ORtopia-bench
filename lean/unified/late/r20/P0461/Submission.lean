import InputContract
open WholeReference MeasureTheory Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
namespace Manuscript
variable {p : Parameter}
def plan (d : Input p) (s : State p) (x : Schedule p) (w : Witness p) (arrived : Prop) : Prop :=
  (∀ i, i ∈ s.pending ↔ ∃ c t, x.job i = some (c,t)) ∧
  (∀ i c a, x.job i = some (c,a) →
     d.team c = i.food ∧ grid d i.placed a ∧
     ((a : ℝ) < s.now → s.prior.job i = some (c,a)) ∧
     (s.now ≤ (a : ℝ) → i.placed < (a : ℝ)) ∧
     (∀ j b, x.job j = some (c,b) → (a = b → i = j) ∧ (a < b → (a : ℝ)+i.prep ≤ b)) ∧
     (∀ v t, carries x i v t → (a : ℝ)+i.prep ≤ t) ∧
     w.arrival i - ((a : ℝ)+i.prep) ≤ d.fresh i.food) ∧
  (∀ i c a, s.prior.job i = some (c,a) → (a : ℝ) ≤ s.now → x.job i = some (c,a)) ∧
  (∀ c, ∀ i ∈ s.pending, d.team c = i.food → ∀ a b, grid d s.now a → grid d s.now b → a < b →
    (∑ j ∈ s.pending, ((a : ℝ)+j.prep)*bit (j.food=i.food ∧ x.job j = some (c,a))) ≤
      (b : ℝ)*bit (x.job i = some (c,b)) + d.horizon*(1-bit (x.job i = some (c,b)))) ∧
  (∀ v, (x.trips v).Pairwise (fun a b => a.depart < b.depart) ∧
    (allStops (x.trips v)).Nodup ∧
    ∀ r ∈ x.trips v, r.stops ≠ [] ∧ grid d (ready s v) r.depart ∧ adjacentList w r.depart r.stops ∧
    (d.twoWave = true → d.cutoff ≤ (r.depart : ℝ)) ∧
    ∀ i ∈ r.stops, i ∈ s.pending ∧ i.placed ≤ (r.depart : ℝ) ∧ (arrived → i.placed < (r.depart : ℝ))) ∧
  (∀ i ∈ s.pending, ∃! v, i ∈ allStops (x.trips v)) ∧
  (∀ i ∈ s.pending, s.now ≤ w.arrival i ∧ w.arrival i ≤ d.horizon) ∧
  (∀ v t, grid d s.now t →
    s.now ≤ w.returned v t ∧ w.returned v t ≤ d.horizon ∧
    (∑ i ∈ s.pending, bit (carries x i v t)) ≤ (d.capacity : ℝ) ∧
    (∑ i ∈ s.pending, bit (carries x i v t))-1 ≤
       ∑ i ∈ s.pending, ∑ j ∈ s.pending, bit (i ≠ j ∧ w.adjacent j i t = true) ∧
    ∀ i ∈ s.pending,
      let y := bit (carries x i v t)
      w.arrival i ≥ t*y+d.drive none (some i) ∧
      w.returned v t ≥ w.arrival i+d.drive (some i) none-d.horizon*(1-y) ∧
      (∀ a, grid d s.now a → a < t → w.returned v a ≤ t*y+d.horizon*(1-y)) ∧
      (∀ j ∈ s.pending, 2*bit (w.adjacent j i t = true) ≤ y + bit (carries x j v t))) ∧
  (∀ i ∈ s.pending, ∀ j ∈ s.pending, i ≠ j → ∀ t, grid d s.now t →
    w.arrival j - w.arrival i ≥ d.drive (some i) (some j)-d.horizon*(1-bit (w.adjacent i j t = true)))
def total (d : Input p) (π : Plan p) (ω : p.Sample) :=
  ∑ k ∈ Finset.range ((d.history ω).length+2),
    (cost d (π (stage d π ω k)) - cost d (stage d π ω k).prior)
end Manuscript
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d π =>
    @Measurable (State p) (Schedule p) d.stateSpace d.actionSpace π ∧ common d π ∧
    (∀ᵐ ω ∂d.law, ∀ k, k ≤ (d.history ω).length + 1 →
      let s := stage d π ω k
      physical d s ∧ ∃ w, Manuscript.plan d s (π s) w (0 < k ∧ k < (d.history ω).length + 1)) ∧
    Integrable (Manuscript.total d π) d.law
  observe := fun _ π => π
  value := fun d π => ∫ ω, Manuscript.total d π ω ∂d.law
  sense := .min
end
