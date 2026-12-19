structure Features (p : Parameter) where
  use : Bool
  base : Fin p.drivers → ℝ
  orderTypeCoef : Fin p.drivers → ℝ
  fareCoef : Fin p.drivers → ℝ
  pickupCoef : Fin p.drivers → ℝ
  valueCoef : Fin p.drivers → ℝ
  orderType : Fin p.orders → ℝ
  fare : Fin p.orders → ℝ
  pickup : Fin p.drivers → Fin p.orders → ℝ
  destValue : Fin p.orders → ℝ

def direct (p : Parameter) : Features p :=
  ⟨false,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
    fun _ => 0,fun _ _ => 0,fun _ => 0⟩

structure NativePlan (p : Parameter) where
  display : Fin p.drivers → Fin p.orders → ℝ
  total : Fin p.drivers → ℝ
  prob : Fin p.drivers → Fin p.orders → ℝ
  refuse : Fin p.drivers → ℝ
  matchProb : Fin p.orders → ℝ

def bit (b : Bool) : ℝ := if b then 1 else 0
def menu {p} (x : NativePlan p) : Plan p := fun i j => decide (x.display i j=1)
def denom {p} (d : Input p) (x : Plan p) (i : Fin p.drivers) :=
  d.decline i + ∑ j, displayedUtility d x i j
theorem denomEq {p} (d : Input p) (x : Plan p) (i) : denom d x i = d.decline i + ∑ j, displayedUtility d x i j := rfl
def expandMenu {p} (d : Input p) (x : Plan p) : NativePlan p :=
  ⟨fun i j => bit (x i j), denom d x, selectionProbability d x,
    fun i => d.decline i / denom d x i, fun j => 1 - ∏ i, (1-selectionProbability d x i j)⟩

theorem chooseBit (b : Bool) : decide (bit b=1) = b := by cases b <;> norm_num [bit]
theorem oneBit (b : Bool) : bit b=0 ∨ bit b=1 := by cases b <;> simp [bit]
theorem bitReal (v : ℝ) (h : v=0 ∨ v=1) : bit (decide (v=1)) = v := by rcases h with rfl|rfl <;> norm_num [bit]
theorem menuBack {p} (d : Input p) (x : Plan p) : menu (expandMenu d x) = x := by
  funext i j; exact chooseBit _
theorem utilBit {p} (d : Input p) (x : Plan p) (i j) :
    d.attractiveness i j * bit (x i j) = displayedUtility d x i j := by
  cases h : x i j <;> simp [displayedUtility,bit,h]

theorem denomPos {p} (d : Input p) (hd : (model p).accepts d) (x : Plan p) (i) : 0 < denom d x i := by
  apply add_pos_of_pos_of_nonneg (hd.2.2.2.2.1 i)
  exact Finset.sum_nonneg (fun j _ => by unfold displayedUtility; split <;> first | exact hd.2.2.2.2.2 i j | exact le_rfl)

theorem distribution {p} (d : Input p) (hd : (model p).accepts d) (x : Plan p) (i) :
    d.decline i / denom d x i + ∑ j, selectionProbability d x i j = 1 := by
  change d.decline i / denom d x i + (∑ j, displayedUtility d x i j / denom d x i) = 1
  rw [← Finset.sum_div,← add_div]
  exact div_self (ne_of_gt (denomPos d hd x i))

theorem bitBound {n : Nat} (b : Fin n → Bool) (cap : Nat) :
    (∑ i, bit (b i)) ≤ min (cap : ℝ) n ↔ (∑ i, if b i then 1 else 0 : Nat) ≤ min cap n := by
  have each (i : Fin n) : bit (b i) = ((if b i then 1 else 0 : Nat) : ℝ) := by cases h : b i <;> simp [h,bit]
  simp only [each,← Nat.cast_sum, ← Nat.cast_min, Nat.cast_le]
