"""Test endpoint tags in a transformed wholesale-price problem.

Constant price two and equiprobable demands zero and two realize the
required moments. On the wholesale interval [3/4,1], the square root
exceeds 1/4, so the quantity gain cannot offset a lower price. This
yields a unique maximizer at one and an observable zero endpoint tag.
"""


TRIAL_IMPORTS = ("Mathlib.Tactic.Linarith",)


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "(Prod.fst x)"
            and "ProfitSharing.model" in reference
            and "abbrev Parameter := Unit" in reference
            and "× (ℝ)" in compiled.get("raw_type", "")
            and all(t in rows for t in (".endpointConvention", "Option.some", "Option.none",
                                        ".demandSq", "Real.sqrt")))


def profile(reference, compiled):
    return "endpoint-share" if applicable(reference, compiled) else None


def trial(reference, compiled, index=0):
    if type(index) is not int or index < 0 or not applicable(reference, compiled):
        raise ValueError("invalid endpoint-share probe")
    return _TRIAL.replace("Trial0", f"Trial{index}")


_TRIAL = """namespace Trial0
open ProfitSharing
private def d0 : Input := ⟨2,1,4,2,2,3/4⟩
private theorem sig : sigma d0 = 1 := by norm_num [sigma,d0]
private theorem cap : threshold d0 = 1 := by
  have hs := Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num)
  norm_num at hs
  unfold threshold
  rw [sig]
  norm_num [d0,hs]
private theorem size (w : ℝ) (hw : wholesaleRange d0 w) :
    0 < gap d0 (alpha d0 w) ∧ 0 < capacity d0 (alpha d0 w) ∧
    1/4 < Real.sqrt (gap d0 (alpha d0 w)) := by
  rw [wholesaleRange,cap] at hw
  have ha : 0 ≤ alpha d0 w ∧ alpha d0 w ≤ 1/4 := by
    norm_num [d0,alpha] at hw ⊢
    constructor <;> linarith
  have hg : 1/16 < gap d0 (alpha d0 w) := by
    have b : beta d0 = 1 := by norm_num [beta,d0]
    rw [gap,b]
    nlinarith [ha.1,ha.2]
  have h := Real.sq_sqrt (show 0 ≤ gap d0 (alpha d0 w) by linarith)
  refine ⟨by linarith,?_,?_⟩
  · rw [capacity,sig,mul_one]
    exact add_pos_of_pos_of_nonneg (by norm_num [d0])
      (div_nonneg ha.1 (Real.sqrt_nonneg _))
  · nlinarith [Real.sqrt_nonneg (gap d0 (alpha d0 w))]
private theorem endAlpha : alpha d0 1 = 0 := by norm_num [d0,alpha]
private theorem opt : uniqueResponse d0 1 := by
  refine ⟨by rw [wholesaleRange,cap]; norm_num [d0],?_⟩
  intro z hz ne
  have root := (size z hz).2.2
  have upper : z < 1 := lt_of_le_of_ne (cap ▸ hz.2) ne
  have a : alpha d0 z = 1-z := by norm_num [alpha,d0]
  have c : d0.cost = 3/4 := rfl
  have profit : wholesaleProfit d0 1 = 1/4 := by
    rw [wholesaleProfit,endAlpha]
    norm_num [capacity,d0]
  rw [profit,wholesaleProfit,capacity,sig,mul_one]
  change (z - d0.cost) * (1 + alpha d0 z / Real.sqrt (gap d0 (alpha d0 z))) < 1/4
  rw [c,mul_add,mul_one,← mul_div_assoc]
  have h : (z - 3/4) * alpha d0 z / Real.sqrt (gap d0 (alpha d0 z)) < alpha d0 z := by
    rw [div_lt_iff (show 0 < Real.sqrt (gap d0 (alpha d0 z)) by linarith),mul_comm (alpha d0 z)]
    exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
  linarith
def sampleInput : Option (Sigma GInput) := some ⟨(),d0⟩
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 450000 =>
    refine some ⟨(),d0,?_⟩
    refine ⟨?_,by norm_num [d0],by norm_num [d0],by rw [sig]; norm_num,
      by rw [cap]; norm_num [d0],fun w h => ⟨(size w h).1,(size w h).2.1⟩,
      1,opt,by norm_num [d0]⟩
    refine ⟨2,fun _ => 1/2,fun _ => 2,fun i => if i.val = 0 then 0 else 2,?_⟩
    norm_num [d0,Fin.sum_univ_succ,Fin.forall_fin_succ]
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 950000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold ()) (b := submitted ())
      d0 (alpha d0 1,1) (admitted.get (by rfl)).2.property
      ⟨opt,le_rfl,by norm_num [alpha,d0]⟩ ?_ (h ())
    rintro ⟨⟨y,z⟩,hy,hp,_⟩
    dsimp only [submitted,gold,WholeReference.model,ProfitSharing.model] at hp
    subst y
    dsimp only [submitted] at hy
    repeat' replace hy := hy.2
    norm_num [sigma,d0] at hy
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome
"""
