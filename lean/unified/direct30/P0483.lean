-- P0483. The current contract has no service time. Rebuild the original
-- first-stage term and prove cancellation using the empirical branch mass.
theorem sameSiteOperation (s : Stop p) (v t : ℝ) (b : Finset (Person p))
    (rest : List (Stop p)) (ht : 0 ≤ t) :
    advance v s.position b (s::rest) t =
      advance v s.position (update b s) rest t := by
  simp [advance,ht]

theorem commonBranchPrice (z old : ℝ) (w q : Branch p → ℝ)
    (hw : (∑ i, w i) = 1) :
    z-old + (∑ i, w i * (q i-z)) = (∑ i, w i * q i) - old := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  abel

def prob (d : Input p) (i : Branch p) := (d.count i:ℝ)/(∑ j, (d.count j:ℝ))
def fare (d : Input p) (f : V p → Anchor p) (c : Call p) (a : Action p) :=
  ∑ v, price d.alpha (d.speed v) (f v).position (f v).aboard (issue f c a v) 0
def score (d : Input p) (x : Plan p) :=
  let first := fare d d.initial d.observed x.current
  first - (∑ v, d.oldCost v) + ∑ i, prob d i *
    (fare d (nextFleet d x.current) (d.forecast i) (x.next i) - first)

theorem scoreGold (d : Input p) (x : Plan p) (hd : (model p).accepts d) :
    (model p).value d x = score d x := by
  have pos : 0 < ∑ j, (d.count j:ℝ) := by exact_mod_cast hd.2.1
  have hw : ∑ i, prob d i = 1 := by
    unfold prob
    rw [← Finset.sum_div, div_self pos.ne']
  exact (commonBranchPrice (fare d d.initial d.observed x.current) (∑ v, d.oldCost v)
    (prob d) (fun i => fare d (nextFleet d x.current) (d.forecast i) (x.next i)) hw).symm
def rows (d : Input p) (x : Plan p) := (model p).feasible d x
theorem rowGold (d : Input p) (x : Plan p) (_ : (model p).accepts d) :
    (model p).feasible d x ↔ rows d x := Iff.rfl
