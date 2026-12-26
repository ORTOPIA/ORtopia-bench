import Proof
set_option autoImplicit false
noncomputable section
open WholeReference Rebates
namespace Exact471

-- singleSet and doubleSet are the two sets in the original manuscript.
def admissible (d : Market) : (p : Bool) → Plan p → Prop
  | false, x => domain x ∧ 0 ≤ base d x ∧
      mixture d (max (rev d true x) 0) (max (rev d false x) 0) - d.forecastingCost ≤ base d x
  | true, (hi,lo) =>
      (domain hi ∧ domain lo) ∧ 0 ≤ rev d true hi ∧ rev d true lo ≤ rev d true hi ∧
      0 ≤ rev d false lo ∧ rev d false hi ≤ rev d false lo ∧
      max 0 (max (base d hi) (base d lo)) ≤ mixture d (rev d true hi) (rev d false lo)-d.forecastingCost

-- profits, with unconditional expected sales for the single menu.
def profit (d : Market) : (p : Bool) → Plan p → ℝ
  | false, x => x.transfer - d.cost*x.amount -
      x.rebate*mixture d (demand (d.cdf true) x.amount) (demand (d.cdf false) x.amount)
  | true, (hi,lo) => mixture d (val d true hi) (val d false lo)

theorem rows (d : Market) (p : Bool) (x : Plan p) :
    (admissible d p x ↔ (submitted p).feasible d x) ∧
    profit d p x = (submitted p).value d x := by
  cases p with
  | false =>
    refine ⟨Iff.rfl,?_⟩
    change _ = mixture d (val d true x) (val d false x)
    simp only [profit,val,mixture]
    ring
  | true =>
    obtain ⟨hi,lo⟩ := x
    exact ⟨Iff.rfl,rfl⟩

def menuSet (d : Market) (p : Bool) : Set (Plan p × ℝ) :=
  {z | admissible d p z.1 ∧ profit d p z.1 = z.2}

def refSet (d : Market) (p : Bool) : Set (Plan p × ℝ) :=
  {z | (gold p).feasible d z.1 ∧ (gold p).value d z.1 = z.2}

theorem menus (d : Market) (hd : (model false).accepts d) :
    menuSet d = refSet d := by
  funext p
  apply Set.ext
  intro z
  have r := rows d p z.1
  have h := both p (d := d) hd z.1
  change (admissible d p z.1 ∧ profit d p z.1 = z.2) ↔
    ((gold p).feasible d z.1 ∧ (gold p).value d z.1 = z.2)
  rw [r.1,r.2,h.1]
  exact and_congr_right (fun f => by rw [h.2 f])

-- Attainment is required, ties go to the single offer. A nonempty
-- unbounded rival has no finite upper bound and cannot be outranked.
def winning (s : (p : Bool) → Set (Plan p × ℝ)) (p : Bool) (x : Plan p) (v : ℝ) : Prop :=
  (x,v) ∈ s p ∧ (∀ z ∈ s p, z.2 ≤ v) ∧
  (s (!p) = ∅ ∨ (BddAbove (Prod.snd '' s (!p)) ∧
    (if p then sSup (Prod.snd '' s (!p)) < v else sSup (Prod.snd '' s (!p)) ≤ v)))

theorem result (d : Market) (hd : (model false).accepts d) (p : Bool) (x : Plan p) (v : ℝ) :
    winning (menuSet d) p x v ↔ winning (refSet d) p x v := by
  rw [menus d hd]

end Exact471
end
#check Exact471.rows
#check Exact471.menus
#check Exact471.result
#print axioms Exact471.rows
#print axioms Exact471.menus
#print axioms Exact471.result
