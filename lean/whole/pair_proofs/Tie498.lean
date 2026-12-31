import Submission
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- For scalar price-independent contexts the largest score maximizer
dominates all tie choices in revenue. One exploration period need not
force this particular tie choice. -/
namespace Tie498
open PrivateScalarPricing Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

theorem dominates {p : Parameter} (d : Input p) (x : Trace p)
    (posted : ∀ t, x.price t ≤ 1) (t : T p) :
    x.price t * logistic (feature d t * d.theta) ≤ logistic (feature d t * d.theta) := by
  apply mul_le_of_le_one_left
  · unfold logistic
    positivity
  · exact posted t

theorem expectedBound {p : Parameter} (d : Input p) (quotes : T p → ℝ)
    (explore : ∀ t, t.val < p.explore → quotes t = 1/2)
    (legal : ∀ t, p.explore ≤ t.val → quotes t ≤ 1) :
    (∑ t, quotes t * logistic (feature d t*d.theta)) ≤ oracle d - loss d := by
  unfold oracle loss
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro t _
  split
  · rename_i early
    rw [explore _ early]
    linarith
  · rename_i late
    rw [sub_zero]
    apply mul_le_of_le_one_left
    · unfold logistic
      positivity
    · exact legal _ (le_of_not_gt late)

/-- Select the low price only when it is a maximizer and a separate
coin permits it. Only a single post-exploration price is published. -/
def choose {p : Parameter} (d : Input p) (x : Trace p) (t : T p) (coin : Bool) : ℝ :=
  if coin = true ∧ score d x t 0 = 1 then 0 else 1

theorem selection {p : Parameter} (d : Input p) (x : Trace p) (t : T p) (coin : Bool) :
    0 ≤ choose d x t coin ∧ choose d x t coin ≤ 1 ∧
      ∀ q, q ≤ 1 → score d x t q ≤ score d x t (choose d x t coin) := by
  unfold choose
  split
  · rename_i ok
    refine ⟨le_rfl,zero_le_one,fun q _ => ?_⟩
    rw [ok.2]
    exact min_le_left _ _
  · exact ⟨zero_le_one,le_rfl,topScore d x t⟩

def mass (r : ℝ) (E : Set ℝ) : ℝ :=
  (if (0:ℝ) ∈ E then r else 0) + (if (1:ℝ) ∈ E then 1-r else 0)

/-- If the independent permission coin has probability at most δ, the
probability of output zero is at most δ in each environment. -/
theorem privateTail (r u δ ε : ℝ) (E : Set ℝ)
    (hr : 0 ≤ r ∧ r ≤ δ) (hu : 0 ≤ u ∧ u ≤ δ) (hd : δ ≤ 1) (he : 0 ≤ ε) :
    mass r E ≤ Real.exp ε * mass u E + δ := by
  have low : mass r E ≤ mass u E + δ := by
    unfold mass
    split_ifs <;> linarith
  have up : 0 ≤ mass u E := by
    unfold mass
    split_ifs <;> linarith
  exact low.trans (add_le_add_right (le_mul_of_one_le_left up (Real.one_le_exp_iff.mpr he)) _)

abbrev p : Parameter := ⟨2,1,1,by decide⟩
def mark : Marks p where
  explore := fun _ => 1/2
  buy := fun _ => 0
  tree := fun _ => 0
  fit := fun _ => 0
  uniforms := by intro t; norm_num

def data : Input p where
  context := fun t => if t.val = 0 then 0 else 8
  endpoints := ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩
  theta := 1
  rho := 1
  gamma := 2
  eps1 := 1
  eps2 := 1
  delta1 := 1/4
  delta2 := 1/4
  valid := by norm_num
  marks := fun _ => mark

def path (a : ℝ) : Trace p where
  price := fun t => if t.val = 0 then 1/2 else a
  sale := fun _ => true
  cache := fun _ => 1
  estimate := fun _ => 0
  calls := fun _ => 0

theorem alternate : choose data (path 0) 1 true = 0 ∧
    ¬ realizes data mark (path 0) := by
  constructor
  · have ft : feature data 1 = 1 := by
      change (1+((8 : ℕ) : ℝ)/8)/2 = 1
      norm_num
    unfold choose score
    rw [ft]
    norm_num [data,path,p,min_def]
  · intro h
    have bad := (h 1).2.1
    norm_num [data,path,p] at bad

theorem noFit : release data mark 1 = 1/4 := by
  norm_num [release,p,data,mark,feature,blockWidth,Fin.sum_univ_succ]

theorem permittedHigh : realizes data mark (path 1) := by
  intro t
  have splitTime : t = 0 ∨ t = 1 := by
    have lt : t.val < 2 := t.isLt
    rcases (show t.val = 0 ∨ t.val = 1 by omega) with h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have bought : mark.buy t < logistic (feature data t*data.theta) := by
    change 0 < logistic _
    unfold logistic
    positivity
  refine ⟨?_,?_,?_⟩
  · rcases splitTime with rfl|rfl
    · norm_num [p,path,data,previous]
    · have rel : release data mark (1 : T p).val = 1/4 := noFit
      have h : ¬ 2 * previous (path 1).cache data.rho 1 < data.rho +
          release data mark (1 : T p).val := by
        rw [rel]
        norm_num [p,path,data,previous]
      rw [dif_neg (fun go => h go.2.1)]
      norm_num [p,path,data,previous]
  · rcases splitTime with rfl|rfl <;> norm_num [p,path,mark]
  · exact (decide_eq_true bought).symm
end
end Tie498
#print axioms Tie498.noFit
#print axioms Tie498.permittedHigh
#print axioms Tie498.dominates
#print axioms Tie498.expectedBound
#print axioms Tie498.selection
#print axioms Tie498.privateTail
#print axioms Tie498.alternate
