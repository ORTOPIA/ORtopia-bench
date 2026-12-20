import Init

namespace ReformulationCheck

structure Market (K W H : Type) where
  horizon : Nat
  initial : K
  firstInfo : H
  history : (H → K × K) → W → Nat → H
  advance : H → K → K → K → H
  stock : (H → K × K) → W → Nat → K
  priceLow : K
  priceHigh : K
  curve : K → K
  shock : W → Nat → K
  penalty : K
  holding : K
  expectation : (H → K × K) → (W → K) → K
  almostSure : (H → K × K) → (W → Prop) → Prop

variable {K W H : Type} [OfNat K 0] [Add K] [Sub K] [Mul K] [Min K] [Max K] [LE K]
variable (m : Market K W H)
abbrev Decisions (K H : Type) := H → K × K
abbrev Path (K W : Type) := W → Nat → K

def demand (π : Decisions K H) (ω : W) (t : Nat) : K :=
  m.curve (π (m.history π ω t)).1 + m.shock ω t
def sales (π : Decisions K H) (ω : W) (t : Nat) : K :=
  min (demand m π ω t) (π (m.history π ω t)).2
def base (π : Decisions K H) (o : Path K W) : Prop :=
  m.almostSure π fun ω =>
    m.stock π ω 0 = m.initial ∧ m.history π ω 0 = m.firstInfo ∧
    ∀ t, t < m.horizon →
      let h := m.history π ω t
      let a := π h
      m.priceLow ≤ a.1 ∧ a.1 ≤ m.priceHigh ∧ m.stock π ω t ≤ a.2 ∧
        m.stock π ω (t+1) = max (a.2 - demand m π ω t) 0 ∧
        m.history π ω (t+1) = m.advance h a.1 a.2 (o ω t)
def profit (π : Decisions K H) (o : Path K W) (ω : W) (t : Nat) :=
  let a := π (m.history π ω t)
  a.1 * o ω t - m.penalty * max (demand m π ω t - a.2) 0 -
    m.holding * max (a.2 - demand m π ω t) 0
def expectedTotal (π : Decisions K H) (q : Path K W) :=
  (List.range m.horizon).foldl (fun acc t => acc + m.expectation π (fun ω => q ω t)) 0

/-- Introduce/remove the recorded sales and period-profit paths. These are
    derived quantities. In particular π receives H only, never the hidden loss
    or realized profit. Paths outside the horizon can use the same definitions. -/
theorem equivalent (π : Decisions K H) (value : K) :
    (∃ (o q : Path K W), base m π o ∧
       (∀ ω t, o ω t = min (demand m π ω t) (π (m.history π ω t)).2) ∧
       (∀ ω t, q ω t = profit m π o ω t) ∧ expectedTotal m π q = value) ↔
    (base m π (sales m π) ∧ expectedTotal m π (profit m π (sales m π)) = value) := by
  constructor
  · rintro ⟨o, q, hf, ho, hq, hv⟩
    have eo : o = sales m π := funext (fun ω => funext (ho ω))
    have eq : q = profit m π o := funext (fun ω => funext (hq ω))
    rw [eo] at hf
    exact ⟨hf, by simpa [eq, eo] using hv⟩
  · rintro ⟨hf, hv⟩
    exact ⟨sales m π, profit m π (sales m π), hf, fun _ _ => rfl, fun _ _ => rfl, hv⟩

end ReformulationCheck
