"""Verified finite control coordinates, complex evolution and risk elimination."""

_HELPERS = r"""
namespace ControlSteps
open WholeReference
open scoped BigOperators
variable {p : Parameter}

private abbrev M (p : Parameter) := Audit56.Mat ℝ p.dim
private abbrev S (p : Parameter) := Fin p.scenarios
private abbrev X (p : Parameter) := Audit56.Point ℝ p.dim p.channels p.scenarios
private abbrev Y (p : Parameter) := Plan p × ℝ × (S p → ℝ) ×
  (S p → Fin p.steps → M p) × (S p → Fin (p.steps+1) → M p) × (S p → ℝ)

private def pad {n : ℕ} {α : Type} [Zero α] (f : Fin n → α) (k : ℕ) : α :=
  if h : k < n then f ⟨k,h⟩ else 0

private def param (d : Input p) : Audit56.Data ℝ p.dim p.channels p.scenarios :=
  ⟨d.drift, d.channel, d.initial, d.target, fun s => pad (d.driftNoise s),
   fun s j => pad (d.noise s j), d.probability,d.dt,d.tail,d.weight,d.penalty,(p.dim : ℝ)⟩

private def root (v : ℝ) : ℝ :=
  if h : ∃ r : ℝ, 0 ≤ r ∧ r * r = v then Classical.choose h else 0

private theorem realRoot (v : ℝ) : root v = Real.sqrt v := by
  unfold root
  split
  · rename_i h
    obtain ⟨pos,eq⟩ := Classical.choose_spec h
    exact ((congrArg Real.sqrt eq).symm.trans (Real.sqrt_mul_self pos)).symm
  · rename_i h
    have hn : v ≤ 0 := le_of_not_gt fun pos =>
      h ⟨_,Real.sqrt_nonneg _,Real.mul_self_sqrt pos.le⟩
    exact (Real.sqrt_eq_zero_of_nonpos hn).symm

private theorem finiteSum (n : ℕ) (f : Fin n → ℝ) : Audit56.sum n f = ∑ i, f i := by
  induction n with
  | zero => simp [Audit56.sum]
  | succ n ih => rw [Audit56.sum,ih,Fin.sum_univ_castSucc]

private def prod {n : ℕ} (a b : Audit56.Mat ℝ n) : Audit56.Mat ℝ n := fun i j =>
  (∑ k, (Audit56.cp (a i k) (b k j)).1, ∑ k, (Audit56.cp (a i k) (b k j)).2)

private def evolve {n : ℕ} (t : ℝ) (h b : Audit56.Mat ℝ n) : Audit56.Mat ℝ n := fun i j =>
  ((b i j).1 + t*(prod h b i j).2, (b i j).2 + -(t*(prod h b i j).1))

private theorem update {n : ℕ} (t : ℝ) (h b : Audit56.Mat ℝ n) :
    Audit56.times (Audit56.kernel t h) b = evolve t h b := by
  funext i j
  have unit (f : Fin n → ℝ) : (∑ k, (if i=k then (1:ℝ) else 0)*f k) = f i := by
    simp [ite_mul]
  apply Prod.ext
  · simp only [Audit56.times, Audit56.kernel, Audit56.cp, finiteSum, evolve, prod]
    rw [← unit (fun k => (b k j).1), Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · simp only [Audit56.times, Audit56.kernel, Audit56.cp, finiteSum, evolve, prod]
    rw [← unit (fun k => (b k j).2), Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring

private def mark {n : ℕ} (a b : Audit56.Mat ℝ n) : ℝ :=
  let z := fun i j => Audit56.cp ((a i j).1,-(a i j).2) (b i j)
  let re := ∑ i, ∑ j, (z i j).1
  let im := ∑ i, ∑ j, (z i j).2
  Real.sqrt (re*re+im*im)

private theorem score {n : ℕ} (a b : Audit56.Mat ℝ n) :
    Audit56.trMod root (Audit56.times (Audit56.dagger a) b) = mark a b := by
  simp only [Audit56.trMod, Audit56.times, Audit56.dagger, zero_sub, finiteSum, realRoot, mark]
  have split (f : Fin n → Fin n → ℝ) :
      (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  rw [split (fun i j => (Audit56.cp ((a i j).1,-(a i j).2) (b i j)).1),
      split (fun i j => (Audit56.cp ((a i j).1,-(a i j).2) (b i j)).2)]

private def gen (d : Input p) (u : Plan p) (s : S p) (k : Fin p.steps) : M p := fun i j =>
  ((1+d.driftNoise s k)*(d.drift i j).1 + ∑ a, u a k*(1+d.noise s a k)*(d.channel a i j).1,
   (1+d.driftNoise s k)*(d.drift i j).2 + ∑ a, u a k*(1+d.noise s a k)*(d.channel a i j).2)

private theorem generate (d : Input p) (x : X p) (s : S p) (k : Fin p.steps) :
    Audit56.hamiltonian (param d) x.u s k.val = gen d (fun a t => x.u a t.val) s k := by
  funext i j
  simp only [Audit56.hamiltonian, param, gen, pad, dif_pos k.isLt, finiteSum]
  simp only [mul_comm, mul_left_comm, mul_assoc]

private def finite (d : Input p) (y : Y p) : Prop :=
  let u := y.1
  let h := y.2.2.2.1
  let b := y.2.2.2.2.1
  let z := y.2.2.2.2.2
  (∀ j k, 0 ≤ u j k ∧ u j k ≤ 1) ∧
  (∀ s k i j, h s k i j = gen d u s k i j) ∧
  (∀ s i j, b s 0 i j = d.initial i j) ∧
  (∀ s k i j, b s (Fin.succ k) i j = evolve d.dt (h s k) (b s (Fin.castSucc k)) i j) ∧
  (∀ s, z s = 1 - mark d.target (b s (Fin.last p.steps)) / (p.dim:ℝ)) ∧
  (∀ s, 0 ≤ y.2.2.1 s ∧ z s - y.2.1 ≤ y.2.2.1 s)

private def risk (d : Input p) (y : Y p) :=
  y.2.1 + (∑ s, d.probability s * y.2.2.1 s) / d.tail

private def price (d : Input p) (y : Y p) :=
  d.weight*(∑ s, d.probability s * y.2.2.2.2.2 s) + (1-d.weight)*risk d y +
    d.penalty * ∑ k, ((∑ j, y.1 j k)-1)*((∑ j, y.1 j k)-1)

private def collect (p : Parameter) (x : X p) : Y p :=
  (fun j k => x.u j k.val, x.threshold, x.excess, fun s k => x.h s k.val,
   fun s k => x.x s k.val, x.loss)

private def expand (d : Input p) (y : Y p) : X p :=
  ⟨fun j => pad (y.1 j), fun s => pad (y.2.2.2.1 s), fun s => pad (y.2.2.2.2.1 s),
   y.2.2.2.2.2, y.2.1, y.2.2.1, risk d y⟩

private theorem unpad {n : ℕ} {α : Type} [Zero α] (f : Fin n → α) :
    ∀ k : Fin n, pad f k.val = f k := by
  intro k
  exact dif_pos k.isLt

private theorem recover (d : Input p) (y : Y p) :
    collect p (expand d y) = y := by
  simp only [collect, expand, unpad]
  all_goals rfl

private theorem indices {n : ℕ} (P : ℕ → Prop) :
    (∀ k, k < n → P k) ↔ ∀ k : Fin n, P k.val :=
  ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩

private theorem faithful (d : Input p) (x : X p) :
    (gold p).feasible d x ↔ finite d (collect p x) ∧ x.risk = risk d (collect p x) := by
  change Audit56.reference p.steps root (param d) x ↔ _
  simp only [Audit56.reference, indices, generate, update, score]
  simp only [finite, collect, param, finiteSum, risk, one_mul, div_eq_mul_inv, mul_comm (d.tail⁻¹)]
  constructor
  · rintro ⟨hg,hb,hi,hl,he,hr,hu⟩
    refine ⟨⟨hu,?_,?_,?_,hl,fun s => (he s).symm⟩,hr⟩
    · intro s k i j; rw [hg s k]
    · intro s i j; exact congrFun (congrFun (hi s) i) j
    · intro s k i j
      exact congrFun (congrFun (hb s k) i) j
  · rintro ⟨⟨hu,hg,hi,hb,hl,he⟩,hr⟩
    refine ⟨?_,?_,?_,hl,fun s => (he s).symm,hr,hu⟩
    · intro s k; funext i j; exact hg s k i j
    · intro s k; funext i j; exact hb s k i j
    · intro s; funext i j; exact hi s i j

private theorem priced (d : Input p) (x : X p) (hx : (gold p).feasible d x) :
    (gold p).value d x = price d (collect p x) := by
  change Audit56.refCost p.steps (param d) x = _
  simp only [Audit56.refCost, Audit56.fee, finiteSum, param, price, (faithful d x |>.mp hx).2, collect]
end ControlSteps
"""

_BRANCH = r"""  | ortopia_try 1400000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      exact ⟨ControlSteps.collect p x, ((ControlSteps.faithful d x).mp hx).1, rfl,
        (ControlSteps.priced d x hx).symm⟩
    · intro d hd y hy
      have h : ControlSteps.finite d y := hy
      have ok : (gold p).feasible d (ControlSteps.expand d y) := by
        rw [ControlSteps.faithful,ControlSteps.recover]
        exact ⟨h,rfl⟩
      refine ⟨ControlSteps.expand d y, ok, ?_, ?_⟩
      · exact congrArg Prod.fst (ControlSteps.recover d y)
      · rw [ControlSteps.priced d _ ok,ControlSteps.recover]
        rfl
"""


def alternatives(pid):
    if pid == "P0056":
        return (), _HELPERS, _BRANCH
    return (), "", ""
