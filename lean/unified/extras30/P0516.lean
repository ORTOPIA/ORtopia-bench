-- P0516. All periods and outcomes. Neither independence, continuity of
-- demand nor linearity of the two policy-dependent operators is required.
theorem leftover (demand target : ℝ) :
    max (target - demand) 0 = target - min demand target := by
  rcases le_total demand target with h|h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_self]

theorem shortfall (demand target : ℝ) :
    max (demand - target) 0 = demand - min demand target := by
  simpa only [min_comm target demand] using leftover target demand

theorem feasibleTarget (inventory requested : ℝ) :
    inventory ≤ max inventory requested := le_max_left _ _

-- General form of the two affine pieces in the older one-period calculation.
-- The price-sign premise belongs to this lemma only. P0516 does not require
-- penalty or holding to be nonnegative, so the graph proof uses sales below.
theorem affineEnvelope (price penalty holding demand target : ℝ)
    (h : 0 ≤ price + penalty + holding) :
    price * min demand target - penalty * max (demand-target) 0 -
      holding * max (target-demand) 0 =
    min ((price+holding)*demand-holding*target)
        ((price+penalty)*target-penalty*demand) := by
  rw [leftover demand target,shortfall demand target]
  rcases le_total demand target with e|e
  · rw [min_eq_left e,min_eq_left (by nlinarith [mul_nonneg h (sub_nonneg.mpr e)])]
    ring
  · rw [min_eq_right e,min_eq_right (by nlinarith [mul_nonneg h (sub_nonneg.mpr e)])]
    ring

def rows (d : Input p) (x : Plan p) :=
  d.almostSure x.post x.target (fun w =>
    d.inventory x.post x.target w 0 = d.initial ∧
    d.history x.post x.target w 0 = d.firstInfo ∧
    ∀ t : Fin p.nPeriod,
      let state := d.history x.post x.target w t.val
      let price := x.post state
      let target := x.target state
      let sold := min (d.curve price + d.shock w t) target
      price ≥ d.low ∧ price ≤ d.high ∧ target ≥ d.inventory x.post x.target w t.val ∧
      d.inventory x.post x.target w (t.val+1) = target - sold ∧
      d.history x.post x.target w (t.val+1) = d.advance state price target sold)
theorem rowGold (d : Input p) (x : Plan p) (_ : (model p).accepts d) :
    (model p).feasible d x ↔ rows d x := by
  simp only [rows,model,leftover]

def score (d : Input p) (x : Plan p) :=
  ∑ t : Fin p.nPeriod, d.expect x.post x.target (fun w =>
    let state := d.history x.post x.target w t.val
    let price := x.post state
    let target := x.target state
    let demand := d.curve price + d.shock w t
    let sold := min demand target
    (price + d.penalty + d.holding)*sold - d.penalty*demand - d.holding*target)
theorem scoreGold (d : Input p) (x : Plan p) (_ : (model p).accepts d) :
    (model p).value d x = score d x := by
  simp only [score,model]
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg (d.expect x.post x.target)
  funext w
  rw [shortfall,leftover]
  ring

