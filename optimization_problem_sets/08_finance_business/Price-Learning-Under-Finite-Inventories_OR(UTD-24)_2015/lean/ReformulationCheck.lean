import Init

namespace ReformulationCheck

abbrev Split (K : Type) := (t : Nat) → (Fin t → K) → (Fin t → Bool) → K
abbrev Paired (K : Type) := (t : Nat) → (Fin t → K × Bool) → K

def pack {K} (π : Split K) : Paired K := fun t h =>
  π t (fun i => (h i).1) (fun i => (h i).2)
def unpack {K} (π : Paired K) : Split K := fun t p s =>
  π t (fun i => (p i, s i))

structure Market (K W : Type) where
  seasons : Nat
  seasonLength : Nat
  capacity : Nat
  low : K
  high : K
  /-- Generated at the common true demand parameter, under the selected price. -/
  purchaseDraw : W → Nat → K → Bool
  expectation : (W → K) → K
  almostSure : (W → Prop) → Prop

structure Trace (K W : Type) where
  price : W → Nat → K
  sale : W → Nat → Bool
  inventory : W → Nat → Nat

variable {K W : Type} [OfNat K 0] [Add K] [LE K]
variable (m : Market K W)
def priceBounds (π : Split K) : Prop :=
  ∀ t p s, m.low ≤ π t p s ∧ π t p s ≤ m.high
def pairedBounds (π : Paired K) : Prop :=
  ∀ t h, m.low ≤ π t h ∧ π t h ≤ m.high
def dynamics (z : Trace K W) : Prop :=
  0 < m.seasonLength ∧ m.almostSure (fun ω => ∀ t, t < m.seasons*m.seasonLength →
    (t % m.seasonLength = 0 → z.inventory ω t = m.capacity) ∧
    ((t+1) % m.seasonLength ≠ 0 → z.inventory ω (t+1) =
      z.inventory ω t - (if z.sale ω t then 1 else 0)) ∧
    z.sale ω t = (if z.inventory ω t = 0 then false else m.purchaseDraw ω t (z.price ω t)))
def splitQuotes (π : Split K) (z : Trace K W) : Prop :=
  ∀ ω t, t < m.seasons*m.seasonLength → z.price ω t =
    π t (fun i => z.price ω i.val) (fun i => z.sale ω i.val)
def pairedQuotes (π : Paired K) (z : Trace K W) : Prop :=
  ∀ ω t, t < m.seasons*m.seasonLength → z.price ω t =
    π t (fun i => (z.price ω i.val, z.sale ω i.val))
def revenue (z : Trace K W) :=
  (List.range (m.seasons*m.seasonLength)).foldl (fun a t =>
    a + m.expectation (fun ω => if z.sale ω t then z.price ω t else 0)) 0

theorem equivalent (rule : Paired K) (z : Trace K W) (value : K) :
    (∃ π, pack π = rule ∧ priceBounds m π ∧ splitQuotes m π z ∧ dynamics m z ∧ revenue m z = value) ↔
    (pairedBounds m rule ∧ pairedQuotes m rule z ∧ dynamics m z ∧ revenue m z = value) := by
  constructor
  · rintro ⟨π, rfl, hb, hq, hd, hv⟩
    exact ⟨fun t h => hb t _ _, hq, hd, hv⟩
  · rintro ⟨hb, hq, hd, hv⟩
    exact ⟨unpack rule, rfl, fun t p s => hb t _, hq, hd, hv⟩

end ReformulationCheck
