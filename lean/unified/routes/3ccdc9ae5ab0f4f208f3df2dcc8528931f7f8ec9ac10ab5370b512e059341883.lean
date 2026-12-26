import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open scoped BigOperators
namespace Censor
variable {p : GParam}
abbrev hist (d : GInput p) (x : GPlan p) := d.history x.post x.target
abbrev inv (d : GInput p) (x : GPlan p) := d.inventory x.post x.target
abbrev P (d : GInput p) (x : GPlan p) := d.almostSure x.post x.target
abbrev E (d : GInput p) (x : GPlan p) := d.expect x.post x.target
def complete (d : GInput p) (stock : p.Hist → ℝ) (x : GPlan p) : GPlan p :=
  ⟨fun h => max d.low (min d.high (x.post h)), fun h => max (stock h) (x.target h)⟩
/-- The sample space indexes the primitive exogenous shocks. The inventory
can be read from the information at the time of quoting. -/
structure Laws (d : GInput p) (stock : p.Hist → ℝ) : Prop where
  start : ∀ x w, inv d x w 0 = d.initial ∧ hist d x w 0 = d.firstInfo
  read : ∀ x w (i : Fin p.nPeriod), stock (hist d x w i.val) = inv d x w i.val
  next : ∀ x w (i : Fin p.nPeriod),
    let h := hist d x w i.val
    let q := d.curve (x.post h) + d.shock w i
    inv d x w (i.val+1) = max (x.target h - q) 0 ∧
    hist d x w (i.val+1) = d.advance h (x.post h) (x.target h) (min q (x.target h))
  full : ∀ x a, (∀ w, a w) → P d x a
  congr : ∀ x y f g, P d x (fun w => f w = g w) → E d x f = E d y g
  mono : ∀ x a b, P d x a → (∀ w, a w → b w) → P d x b
  linear : ∀ x (f : Fin p.nPeriod → p.Omega → ℝ),
    E d x (fun w => ∑ i, f i w) = ∑ i, E d x (f i)

def gain (d : GInput p) (x : GPlan p) (i : Fin p.nPeriod) (w : p.Omega) :=
  let h := hist d x w i.val
  let q := d.curve (x.post h) + d.shock w i
  x.post h * min q (x.target h) - d.penalty * max (q-x.target h) 0 -
    d.holding * max (x.target h-q) 0

theorem value (d : GInput p) {s} (h : Laws d s) (x : GPlan p) :
    (submitted p).value d x = (gold p).value d x :=
  h.linear x (gain d x)

theorem along (d : GInput p) {s} (h : Laws d s) (x : GPlan p)
    (hx : (gold p).feasible d x) :
    (gold p).value d x = (gold p).value d (complete d s x) := by
  let y := complete d s x
  change (∑ i, E d x (gain d x i)) = ∑ i, E d y (gain d y i)
  apply Finset.sum_congr rfl
  intro i _
  apply h.congr
  refine h.mono x _ _ hx ?_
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
      rw [(h.next y w j).2,(h.next x w j).2,show hist d y w j.val = hist d x w j.val from ih (Nat.le_of_lt hn),
        (same j).1,(same j).2]
  dsimp only [gain]
  rw [he i.val i.isLt.le,(same i).1,(same i).2]

theorem lift (d : GInput p) (ha : (gold p).accepts d) {s} (h : Laws d s) (x : GPlan p) :
    (submitted p).feasible d (complete d s x) := by
  let y := complete d s x
  refine ⟨fun j => ⟨le_max_left _ _,max_le ha.2.2.le (min_le_left _ _)⟩,h.start y,?_,?_,?_⟩
  · intro w i
    exact le_trans (h.read y w i).symm.le (le_max_left _ _)
  · intro w i
    obtain ⟨e,_⟩ := h.next y w i
    refine ⟨e,?_⟩
    change inv d y w (i.val+1) = _
    rw [e]
    generalize y.target (hist d y w i.val) = a
    generalize d.curve (y.post (hist d y w i.val)) + d.shock w i = b
    change max (a-b) 0 = a - min b a
    rcases le_total a b with le|le
    · rw [min_eq_right le,sub_self,max_eq_right (sub_nonpos.mpr le)]
    · rw [min_eq_left le,max_eq_left (sub_nonneg.mpr le)]
  · exact fun w i _ => (h.next y w i).2

theorem back (d : GInput p) {s} (h : Laws d s) (x : GPlan p)
    (hx : (submitted p).feasible d x) : (gold p).feasible d x := by
  apply h.full x
  intro w
  refine ⟨(h.start x w).1,(h.start x w).2,?_⟩
  intro i
  exact ⟨(hx.1 _).1,(hx.1 _).2,hx.2.2.1 w i,h.next x w i⟩

theorem idem (d : GInput p) (ha : (gold p).accepts d) (s) (x : GPlan p) :
    complete d s (complete d s x) = complete d s x := by
  unfold complete
  congr 1
  · funext j
    rw [min_eq_right (max_le ha.2.2.le (min_le_left _ _)), max_eq_right (le_max_left _ _)]
  · funext j
    rw [max_eq_right (le_max_left _ _)]
end Censor

theorem effective (p : GParam) (s : GInput p → p.Hist → ℝ) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ Censor.Laws d (s d)
                 observe := fun d x => Censor.complete d (s d) ((gold p).observe d x)}
    {submitted p with observe := fun d x => Censor.complete d (s d) ((submitted p).observe d x)} := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x hx
    exact ⟨_,Censor.lift d h.1 h.2 x,Censor.idem d h.1 (s d) x,
      (Censor.value d h.2 _).trans (Censor.along d h.2 x hx).symm⟩
  · exact fun d h x hx => ⟨x,Censor.back d h.2 x hx,rfl,(Censor.value d h.2 x).symm⟩
end
#print axioms effective


#check effective

#check effective
