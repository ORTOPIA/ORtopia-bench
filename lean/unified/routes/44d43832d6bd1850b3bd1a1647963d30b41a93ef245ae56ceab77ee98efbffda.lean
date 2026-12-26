import Upgrade
import Mathlib.MeasureTheory.Integral.Bochner
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
open MeasureTheory Censor
open scoped BigOperators
variable {p : GParam}
structure Facts (d : GInput p) (stock : p.Hist → ℝ) : Prop where
  start : ∀ x w, inv d x w 0 = d.initial ∧ hist d x w 0 = d.firstInfo
  read : ∀ x w (i : Fin p.nPeriod), stock (hist d x w i.val) = inv d x w i.val
  next : ∀ x w (i : Fin p.nPeriod),
    let h := hist d x w i.val
    let q := d.curve (x.post h) + d.shock w i
    inv d x w (i.val+1) = max (x.target h - q) 0 ∧
    hist d x w (i.val+1) = d.advance h (x.post h) (x.target h) (min q (x.target h))
  full : ∀ x a, (∀ w, a w) → P d x a
  mono : ∀ x a b, P d x a → (∀ w, a w → b w) → P d x b
theorem along (d : GInput p) {s} (h : Facts d s) (x : GPlan p) (hx : (gold p).feasible d x)
    (i : Fin p.nPeriod) :
    P d x (fun w => gain d x i w = gain d (complete d s x) i w) := by
  let y := complete d s x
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

theorem lift (d : GInput p) (ha : (gold p).accepts d) {s} (h : Facts d s) (x : GPlan p) :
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

theorem back (d : GInput p) {s} (h : Facts d s) (x : GPlan p)
    (hx : (submitted p).feasible d x) : (gold p).feasible d x := by
  apply h.full x
  intro w
  refine ⟨(h.start x w).1,(h.start x w).2,?_⟩
  intro i
  exact ⟨(hx.1 _).1,(hx.1 _).2,hx.2.2.1 w i,h.next x w i⟩


-- The recorder may use any history representation that can return the
-- physical stock remaining after an observed quantity of sales.
structure Input (p : GParam) [MeasurableSpace p.Omega] where
  raw : GInput p
  read : p.Hist → ℝ
  initial : read raw.firstInfo = raw.initial
  update : ∀ h v s q, read (raw.advance h v s q) = s-q
  law : Measure p.Omega
  prob : IsProbabilityMeasure law

variable [MeasurableSpace p.Omega]
def record (a : Input p) (post target : p.Hist → ℝ) (w : p.Omega) :
    ℕ → p.Hist
  | 0 => a.raw.firstInfo
  | n+1 =>
    let h := record a post target w n
    if ht : n < p.nPeriod then
      let q := a.raw.curve (post h) + a.raw.shock w ⟨n,ht⟩
      a.raw.advance h (post h) (target h) (min q (target h))
    else h
def data (a : Input p) : GInput p :=
  {a.raw with
   history := record a
   inventory := fun v s w n => a.read (record a v s w n)
   expect := fun _ _ f => ∫ w, f w ∂a.law
   almostSure := fun _ _ e => ∀ᵐ w ∂a.law, e w}
theorem PricingAux (s q : ℝ) : max (s-q) 0 = s-min q s := by
  rcases le_total q s with h|h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h),sub_self]
theorem records (a : Input p) : Facts (data a) a.read := by
  constructor
  · exact fun _ _ => ⟨a.initial,rfl⟩
  · exact fun _ _ _ => rfl
  · intro x w i
    dsimp only [inv,hist,data]
    rw [record, dif_pos i.isLt]
    refine ⟨?_,rfl⟩
    rw [a.update]
    exact (PricingAux _ _).symm
  · exact fun _ _ h => Filter.eventually_of_forall h
  · exact fun _ _ _ h g => Filter.Eventually.mono
      (show ∀ᵐ w ∂a.law, _ from h) g

def finite (a : Input p) (x : GPlan p) := ∀ i, Integrable (gain (data a) x i) a.law
theorem price (a : Input p) (x : GPlan p) (hf : finite a x) :
    (submitted p).value (data a) x = (gold p).value (data a) x := by
  change (∫ w, ∑ i, gain (data a) x i w ∂a.law) = ∑ i, ∫ w, gain (data a) x i w ∂a.law
  exact integral_finset_sum _ (fun i _ => hf i)

def read (p : GParam) [MeasurableSpace p.Omega] (first : Bool) :
    ModelJudge.Model (Input p) (GPlan p) (GValue p) where
  Raw _ := GPlan p
  accepts a := (gold p).accepts (data a)
  feasible a x :=
    (if first then (gold p).feasible (data a) x else (submitted p).feasible (data a) x) ∧ finite a x
  observe a x := complete (data a) a.read x
  value a x := if first then (gold p).value (data a) x else (submitted p).value (data a) x
  sense := if first then (gold p).sense else (submitted p).sense
theorem result (p : GParam) [MeasurableSpace p.Omega] :
    PlanGraph.Equivalent (read p true) (read p false) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · rintro a ha x ⟨hx,hf⟩
    let y := complete (data a) a.read x
    have eq (i : Fin p.nPeriod) : gain (data a) x i =ᶠ[ae a.law] gain (data a) y i :=
      along (data a) (records a) x hx i
    have fy : finite a y := fun i => (hf i).congr (eq i)
    refine ⟨y,⟨lift _ ha (records a) x,fy⟩,idem _ ha a.read x,(price a y fy).trans ?_⟩
    change (∑ i, ∫ w, gain (data a) y i w ∂a.law) =
      ∑ i, ∫ w, gain (data a) x i w ∂a.law
    exact Finset.sum_congr rfl (fun i _ => integral_congr_ae (eq i).symm)
  · rintro a _ x ⟨hx,hf⟩
    exact ⟨x,⟨back _ (records a) x hx,hf⟩,rfl,(price a x hf).symm⟩
end R15
end
#print axioms R15.result
#check R15.result
