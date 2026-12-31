"""Separate an exhausted-stock policy from a diagonal time constraint.

An inverse-square demand law gives a continuous, concave revenue curve
sqrt(l) - l. Completing a square verifies optimal intensity at every
nonnegative opportunity cost. With empty stock the submitted dynamics
are vacuous. A policy can then vanish on the sampled seed/time diagonal
and remain nonzero at an admissible point off that diagonal.
"""

IMPORTS = ("Mathlib.Data.Real.Sqrt",
           "Mathlib.Tactic.NormNum",
           "Mathlib.Tactic.Linarith",
           "Mathlib.Tactic.FieldSimp",
           "Mathlib.Tactic.Ring",
           "Mathlib.Tactic.Positivity")


def applicable(reference, compiled):
    return (compiled.get("observe") == "(Prod.fst x)"
            and all("private def " + t + " " in reference for t in (
                "rates", "revenue", "regular", "controls", "lastTime", "pathLaw"))
            and "p.inventory ≤ k" in reference
            and all(t in compiled.get("feasible", "") for t in (
                ".rate", ".inventory", ".horizon", ".demand", ".inverse", "Nat.pred")))


def source(reference, compiled):
    if not applicable(reference, compiled):
        raise ValueError("expected intensity controls with optional sale times")
    return _PROOF


_PROOF = """
open WholeReference Set Filter
open private rates revenue regular controls lastTime from WholeReference
namespace EndPolicy

private abbrev point : GParam := ⟨0⟩
private def data : Input point where
  horizon := 1
  demand := fun q => ((q+1)⁻¹)^2
  nullPrice := none
  inverse := fun l => (Real.sqrt l)⁻¹ - 1

private theorem inverse {q : ℝ} (hq : 0 ≤ q) : data.inverse (data.demand q) = q := by
  change (Real.sqrt (((q+1)⁻¹)^2))⁻¹ - 1 = q
  rw [Real.sqrt_sq (by positivity),inv_inv]
  ring
private theorem revenueEq : revenue data = fun l => Real.sqrt l - l := by
  funext l
  by_cases h : l = 0
  · simp [h,revenue]
  simp only [revenue,if_neg h,data,mul_sub,mul_one]
  rcases lt_or_gt_of_ne h with hl|hl
  · simp [Real.sqrt_eq_zero_of_nonpos hl.le]
  have h0 := Real.sqrt_pos.2 hl
  have he : l * (Real.sqrt l)⁻¹ = Real.sqrt l := by
    rw [← div_eq_mul_inv,div_eq_iff h0.ne']
    exact (Real.mul_self_sqrt hl.le).symm
  rw [he]
private theorem decreasing : AntitoneOn data.demand (Ici 0) := by
  intro x hx y hy le
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have h : (y+1)⁻¹ ≤ (x+1)⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  change ((y+1)⁻¹)^2 ≤ ((x+1)⁻¹)^2
  exact pow_le_pow_left (by positivity) h 2
private theorem interval : rates data = Icc 0 1 := by
  ext l
  constructor
  · rintro (e|⟨q,hq,rfl⟩)
    · subst l
      exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨sq_nonneg _,(decreasing (mem_Ici.mpr le_rfl) hq hq).trans (by norm_num [data])⟩
  · rintro ⟨h,v⟩
    rcases eq_or_lt_of_le h with e|e
    · exact Or.inl e.symm
    right
    refine ⟨(Real.sqrt l)⁻¹-1,?_,?_⟩
    · change 0 ≤ (Real.sqrt l)⁻¹ - 1
      rw [sub_nonneg,← one_div,le_div_iff (Real.sqrt_pos.2 e),one_mul]
      exact Real.sqrt_le_one.mpr v
    · simp only [data,sub_add_cancel,inv_inv,Real.sq_sqrt h]

private def root (a : ℝ) := (2*(1+a))⁻¹
private def pick (a : ℝ) := (root a)^2
private def best (a : ℝ) := revenue data (pick a) - pick a*a
private theorem within {a : ℝ} (ha : 0 ≤ a) : pick a ∈ Icc (0:ℝ) 1 := by
  have h : root a ≤ 1 := by
    unfold root
    rw [← one_div,div_le_iff (by positivity)]
    linarith
  have k : 0 ≤ root a := by
    unfold root
    positivity
  exact ⟨sq_nonneg _, by unfold pick; nlinarith⟩
private theorem margin {a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) :
    revenue data l - l*a ≤ best a ∧
    (best a = revenue data l - l*a → pick a ≤ l) := by
  have pos : 0 < 1+a := by linarith
  have k : 0 ≤ root a := by
    unfold root
    positivity
  have step : 2*(1+a)*root a = 1 := mul_inv_cancel (by positivity)
  have diff : best a - (revenue data l - l*a) = (1+a)*(Real.sqrt l-root a)^2 := by
    unfold best pick
    rw [revenueEq]
    dsimp only
    rw [Real.sqrt_sq k]
    have h1 := congrArg (fun z => z * (Real.sqrt l - root a)) step
    have h2 := congrArg (fun z => z * (1+a)) (Real.sq_sqrt hl)
    dsimp only at h1 h2
    linarith only [h1,h2]
  refine ⟨sub_nonneg.mp (diff.symm ▸ mul_nonneg pos.le (sq_nonneg _)),?_⟩
  intro he
  rw [he,sub_self] at diff
  have e := (mul_eq_zero.mp diff.symm).resolve_left pos.ne'
  have er : Real.sqrt l = root a := by nlinarith
  unfold pick
  rw [← er,Real.sq_sqrt hl]

private theorem limit :
    Tendsto data.demand atTop (nhds 0) ∧ Tendsto (fun q => q*data.demand q) atTop (nhds 0) := by
  have h : Tendsto (fun q : ℝ => q+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => le_add_of_nonneg_right zero_le_one) tendsto_id
  have k : Tendsto (fun q : ℝ => (q+1)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp h
  have e : Tendsto data.demand atTop (nhds 0) := by simpa [data] using k.pow 2
  refine ⟨e,?_⟩
  have hh : Tendsto (fun q => (q+1)⁻¹ - data.demand q) atTop (nhds 0) := by
    simpa using k.sub e
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with q hq
  dsimp only [data]
  have h0 : 0 < q+1 := by linarith
  field_simp
  ring
private theorem ok : (gold point).accepts data := by
  change regular data
  have cont : Continuous (revenue data) := by
    rw [revenueEq]
    exact Real.continuous_sqrt.sub continuous_id
  have revenueZero : revenue data 0 = 0 := by simp [revenue]
  refine ⟨zero_lt_one,fun _ _ => sq_nonneg _,decreasing,?_,?_,
    fun _ h _ => inverse h,limit,cont.continuousOn,?_,?_,?_,?_⟩
  · intro a ha b hb e
    simpa only [inverse ha,inverse hb] using congrArg data.inverse e
  · intro q hq
    have hp : 0 < data.demand q := by dsimp [data]; positivity
    exact iff_of_false hp.ne' (by simp [data])
  · refine ⟨best 0,?_⟩
    rintro _ ⟨l,hl,rfl⟩
    rw [interval] at hl
    simpa using (margin (a := 0) le_rfl hl.1).1
  · rw [interval]
    rintro l ⟨l0,l1⟩ m ⟨m0,m1⟩ a ha ha'
    have b := sub_nonneg.mpr ha'
    have low := add_nonneg (mul_nonneg ha l0) (mul_nonneg b m0)
    refine ⟨⟨low,by nlinarith⟩,?_⟩
    rw [revenueEq]
    have k := add_nonneg (mul_nonneg ha (Real.sqrt_nonneg l))
      (mul_nonneg b (Real.sqrt_nonneg m))
    have hh : (a*Real.sqrt l + (1-a)*Real.sqrt m)^2 ≤ a*l + (1-a)*m := by
      have h1 := mul_nonneg (mul_nonneg ha b) (sq_nonneg (Real.sqrt l - Real.sqrt m))
      have h2 := congrArg (fun z => a*z) (Real.sq_sqrt l0)
      have h3 := congrArg (fun z => (1-a)*z) (Real.sq_sqrt m0)
      dsimp only at h2 h3
      linarith only [h1,h2,h3]
    dsimp only
    linarith only [(Real.le_sqrt k low).mpr hh]
  · simpa only [revenueZero] using
      (cont.continuousWithinAt (s := rates data) (x := 0)).tendsto
  · rw [interval]
    refine ⟨pick 0,within le_rfl,?_,?_⟩
    · intro q hq
      simpa [best] using (margin (a := 0) le_rfl hq.1).1
    · intro q hq e
      apply (margin (a := 0) le_rfl hq.1).2
      simp [best,e]

private def edge : Plan point :=
  ⟨fun _ _ seed t => if t = 1-seed then 0 else 1⟩
end EndPolicy
open EndPolicy

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 880000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold point) (b := submitted point) data
      (edge,(fun _ _ => 0),best,pick) ok ?_ ?_ (h point)
    · dsimp only [submitted]
      refine ⟨?_,fun _ _ => rfl,?_,?_,?_,?_,?_,?_,?_⟩
      · intro a ha
        simpa [data] using within ha
      · rintro a l ⟨ha,hl,_⟩
        exact (margin ha hl).1
      · rintro a l ⟨ha,hl,_,e⟩
        exact (margin ha hl).2 e
      · exact fun _ _ _ => ⟨le_rfl,fun _ => rfl⟩
      · exact fun _ _ _ => sub_nonneg.mpr le_rfl
      · rintro n t ⟨hn,hu,_⟩
        exact ((Nat.not_lt_of_ge hu) hn).elim
      · intro _ _ _ _ e he
        exact ⟨e,he,fun _ _ => by simpa using he⟩
      · intro k f t g
        have eq : k = 0 := Nat.eq_zero_of_le_zero g.1
        simp [eq,point,data,edge]
    · rintro ⟨y,hy,hp,_⟩
      change y.policy = edge at hp
      have u := (hy.1 0).2 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
        0 ⟨le_rfl,zero_le_one⟩ 0 ⟨le_refl _,zero_le_one⟩
      have z := u.2 le_rfl
      rw [hp] at z
      norm_num [edge] at z
  | exact .unknown
#print axioms finding
#reduce finding.status
end
"""
