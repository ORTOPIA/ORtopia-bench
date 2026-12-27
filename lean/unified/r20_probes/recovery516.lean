import Submission

/-!
For censored demand the observed history is the list of past quotations,
target levels and sales.  The previous target less observed sales is exactly
the next stock.  Build both state fields from these observations and the
exogenous shocks; do not trust a caller-supplied trace on null paths.
-/
namespace Stock39
open MeasureTheory WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {p : Parameter}

abbrev hist (d : Input p) (x : Plan p) := d.history x.post x.target
abbrev inv (d : Input p) (x : Plan p) := d.inventory x.post x.target

structure Dynamics (d : Input p) (stock : p.Hist → ℝ) : Prop where
  start : ∀ x w, inv d x w 0 = d.initial ∧ hist d x w 0 = d.firstInfo
  read : ∀ x w (i : Fin p.nPeriod), stock (hist d x w i.val) = inv d x w i.val
  step : ∀ x w (i : Fin p.nPeriod),
    let h := hist d x w i.val
    let q := d.curve (x.post h) + d.shock w i
    inv d x w (i.val+1) = max (x.target h - q) 0 ∧
    hist d x w (i.val+1) = d.advance h (x.post h) (x.target h) (min q (x.target h))

theorem balance (a b : ℝ) : max (a-b) 0 = a - min b a := by
  rcases le_total a b with le|le
  · rw [min_eq_right le,sub_self,max_eq_right (sub_nonpos.mpr le)]
  · rw [min_eq_left le,max_eq_left (sub_nonneg.mpr le)]

-- This encoding is independent of the supplied history and inventory oracles.
abbrev Tape := List (ℝ × ℝ × ℝ)
def onHand (initial : ℝ) : Tape → ℝ
  | [] => initial
  | (_,target,sale)::_ => target - sale

def trace (d : Input p) (post target : Tape → ℝ) (w : p.Omega) : Nat → Tape
  | 0 => []
  | n+1 =>
    let h := trace d post target w n
    if hn : n < p.nPeriod then
      (post h, target h, min (d.curve (post h) + d.shock w ⟨n,hn⟩) (target h))::h
    else h

def encoded (p : Parameter) : Parameter :=
  ⟨p.nPeriod, Tape, p.Omega, p.measurable⟩

def data (d : Input p) : Input (encoded p) where
  low := d.low
  high := d.high
  initial := d.initial
  penalty := d.penalty
  holding := d.holding
  curve := d.curve
  shock := d.shock
  firstInfo := []
  advance := fun h price y o => (price,y,o)::h
  inventory := fun post target w n => onHand d.initial (trace (p:=p) d post target w n)
  history := trace (p:=p) d
  law := d.law

theorem dynamics (d : Input p) : Dynamics (data d) (onHand d.initial) := by
  refine ⟨fun _ _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl,?_⟩
  intro x w i
  have hn : i.val < p.nPeriod := i.isLt
  dsimp only [hist,inv,data]
  rw [trace, dif_pos hn]
  exact ⟨(balance _ _).symm,rfl⟩

def complete (d : Input p) (stock : p.Hist → ℝ) (x : Plan p) : Plan p :=
  ⟨fun h => max d.low (min d.high (x.post h)), fun h => max (stock h) (x.target h)⟩

def gain (d : Input p) (x : Plan p) (w : p.Omega) :=
  ∑ i : Fin p.nPeriod,
    let h := hist d x w i.val
    let q := d.curve (x.post h) + d.shock w i
    x.post h * min q (x.target h) - d.penalty * max (q-x.target h) 0 -
      d.holding * max (x.target h-q) 0

-- On a full-measure set, both controls and observed histories agree at
-- every date. The completion only extends the policy away from that set.
theorem along (d : Input p) {s} (h : Dynamics d s) (x : Plan p)
    (hx : (model p).feasible d x) :
    gain d x =ᵐ[d.law] gain d (complete d s x) := by
  let y := complete d s x
  apply Filter.Eventually.mono hx.2
  intro w facts
  have same (j : Fin p.nPeriod) :
      y.post (hist d x w j.val) = x.post (hist d x w j.val) ∧
      y.target (hist d x w j.val) = x.target (hist d x w j.val) := by
    obtain ⟨a,b,c,_⟩ := facts.2.2 j
    exact ⟨by dsimp [y,complete,hist]; rw [min_eq_right b, max_eq_right a],
      max_eq_right (le_trans (h.read x w j).le c)⟩
  have he (n : Nat) (hn : n ≤ p.nPeriod) : hist d y w n = hist d x w n := by
    induction n with
    | zero => exact (h.start y w).2.trans (h.start x w).2.symm
    | succ n ih =>
      let j : Fin p.nPeriod := ⟨n,hn⟩
      change hist d y w (j.val+1) = hist d x w (j.val+1)
      rw [(h.step y w j).2,(h.step x w j).2,
        show hist d y w j.val = hist d x w j.val from ih (Nat.le_of_lt hn),
        (same j).1,(same j).2]
  change gain d x w = gain d y w
  unfold gain
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [he i.val i.isLt.le,(same i).1,(same i).2]

theorem recover (d : Input p) (ha : (model p).accepts d) {s} (h : Dynamics d s) :
    (model p).sense = (submitted p).sense ∧
    (∀ x, (model p).feasible d x →
      (submitted p).feasible d (complete d s x) ∧
      (submitted p).value d (complete d s x) = (model p).value d x) ∧
    (∀ x : Plan p, (submitted p).feasible d x →
      (model p).feasible d x ∧ (model p).value d x = (submitted p).value d x) := by
  refine ⟨rfl,?_,?_⟩
  · intro x hx
    let y := complete d s x
    have e : gain d x =ᵐ[d.law] gain d y := along d h x hx
    have pos : SignedIntegral.pos d.law (gain d x) = SignedIntegral.pos d.law (gain d y) :=
      lintegral_congr_ae (e.mono fun _ eq => congrArg ENNReal.ofReal eq)
    have neg : SignedIntegral.neg d.law (gain d x) = SignedIntegral.neg d.law (gain d y) :=
      lintegral_congr_ae (e.mono fun _ eq => congrArg (fun a : ℝ => ENNReal.ofReal (-a)) eq)
    refine ⟨⟨?_,fun j => ⟨le_max_left _ _,max_le ha.2.2.2.le (min_le_left _ _)⟩,
        h.start y,?_,?_,fun w i _ => (h.step y w i).2⟩,?_⟩
    · change SignedIntegral.pos d.law (gain d y) ≠ ⊤
      rw [← pos]
      exact hx.1
    · intro w i
      exact le_trans (h.read y w i).symm.le (le_max_left _ _)
    · intro w i
      have e' := (h.step y w i).1
      exact ⟨e',e'.trans (balance _ _)⟩
    · change SignedIntegral.integral d.law (gain d y) = SignedIntegral.integral d.law (gain d x)
      unfold SignedIntegral.integral
      rw [pos,neg]
  · intro x hx
    refine ⟨⟨hx.1,?_⟩,rfl⟩
    apply Filter.eventually_of_forall
    intro w
    refine ⟨(h.start x w).1,(h.start x w).2,?_⟩
    intro i
    exact ⟨(hx.2.1 _).1,(hx.2.1 _).2,hx.2.2.2.1 w i,h.step x w i⟩

-- No assumptions on the shock support, inventory law or stock transition
-- have to be added to the primitive input. The transition is constructed.
theorem physical (d : Input p) (ha : (model p).accepts d) :
    let q := encoded p
    let a := data d
    (model q).accepts a ∧ (model q).sense = (submitted q).sense ∧
    (∀ x, (model q).feasible a x →
      (submitted q).feasible a (complete a (onHand d.initial) x) ∧
      (submitted q).value a (complete a (onHand d.initial) x) = (model q).value a x) ∧
    (∀ x : Plan q, (submitted q).feasible a x →
      (model q).feasible a x ∧ (model q).value a x = (submitted q).value a x) :=
  ⟨ha, recover (data d) ha (dynamics d)⟩

end
end Stock39
#print axioms Stock39.dynamics
#print axioms Stock39.along
#print axioms Stock39.recover
#print axioms Stock39.physical
