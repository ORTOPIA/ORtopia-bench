-- The selected transit replay permits a frozen terminal state. It has no
-- global scalar objective. A nonempty continuation requires an actual step.
open TransitReplay in
theorem settingsOK (d : TransitReplay.Input p) :
    0 ≤ d.gamma ∧ d.gamma ≤ 1 ∧ 0 ≤ d.beta :=
  ⟨d.operating.2.1,d.operating.2.2.1,d.operating.2.2.2.1⟩

open TransitReplay in
theorem noDispatch (d : TransitReplay.Input p) (pos : Bool) (w z : World p)
    (openEpoch : w.halt.isSome = false)
    (trigger : ¬ w.now ≤ max ((w.epoch:ℝ)*d.gap) d.warmup)
    (rates : definedRates d w)
    (noneLegal : ∀ a, ¬ legal d pos (estimate d w) a)
    (h : relocate d pos w z) : z.halt = some .noRelocation := by
  simp only [relocate,openEpoch,decide_eq_false trigger,Bool.false_or,
    Bool.false_eq_true,if_false,if_pos rates] at h
  rcases h with ⟨a,ok,_⟩ | ⟨_,rfl⟩
  · exact (noneLegal a ok.1).elim
  · rfl

open TransitReplay in
theorem frozenStops (d : TransitReplay.Input p) (w : World p) (neg pos : Bool)
    (h : w.halt.isSome) (z : World p) : ¬ step d neg pos w z := by
  intro hs
  have hn := hs.1
  cases e : w.halt <;> simp [e] at hn h

open TransitReplay in
theorem noFrozenContinuation (d : TransitReplay.Input p) (w : World p) (neg pos : Bool)
    (h : w.halt.isSome) (z : World p) (zs : List (World p)) :
    ¬ complete d neg pos w (z::zs) := by
  rw [complete]
  exact fun hc => frozenStops d w neg pos h z hc.1

open TransitReplay in
theorem terminal (d : TransitReplay.Input p) (w : World p) :
    ends d w ↔ w.halt.isSome ∨ (w.halt.isNone ∧ nextEvent d w = none) := by
  cases e : w.halt <;> simp [ends,e]

open TransitReplay in
def replay (d : TransitReplay.Input p) (neg pos : Bool)
    (w : World p) (path : List (World p)) : Prop :=
  (path.foldr (fun z (tail : World p → Prop) current => step d neg pos current z ∧ tail z)
    (fun last => last.halt.isSome ∨ (last.halt.isNone ∧ nextEvent d last = none))) w

open TransitReplay in
theorem replayEq (d : TransitReplay.Input p) (neg pos : Bool)
    (w : World p) (path : List (World p)) :
    complete d neg pos w path ↔ replay d neg pos w path := by
  induction path generalizing w with
  | nil => rw [complete]; exact terminal d w
  | cons z zs ih => rw [complete]; exact and_congr Iff.rfl (ih z)

def rows (d : Input p) (x : Plan p) := ∀ a b, replay d a b (TransitReplay.initial d) (x a b)
theorem rowGold (d : Input p) (x : Plan p) (_ : (model p).accepts d) :
    (model p).feasible d x ↔ rows d x :=
  forall_congr' fun a => forall_congr' fun b => replayEq d a b _ _
def score (_ : Input p) (_ : Plan p) := ()
theorem scoreGold (d : Input p) (x : Plan p) (_ : (model p).accepts d) :
    (model p).value d x = score d x := rfl
