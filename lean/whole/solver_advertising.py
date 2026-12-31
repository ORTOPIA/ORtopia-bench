"""Transfer robust reach constraints and calibrated binomial penalties.

The clipped ramp in each binomial term contributes zero below the floor,
a fractional weight at it and one above it. The proof also connects an
exponential series to real powers on the admissible knot domain. The two
forms of interpolated reach then agree by ring identities. Both directions
transport the hidden variables, including those outside the target sets.
"""

IMPORTS = ("Mathlib.Analysis.SpecialFunctions.Exponential",
           "Mathlib.Analysis.SpecialFunctions.Pow.Real",
           "Mathlib.Tactic.Linarith",
           "Mathlib.Tactic.Positivity",
           "Mathlib.Tactic.FieldSimp",
           "Mathlib.Tactic.Ring",
           "Mathlib.Tactic.NormNum")


def applicable(reference, compiled):
    return (compiled.get("observe") == "(Prod.fst x)"
            and all("def " + t + " " in reference for t in (
                "expReal", "powReal", "reachCurve", "reachLine", "tailBound",
                "calibrated", "revenue", "promises"))
            and all(t in compiled.get("feasible", "") for t in (
                ".targetS", ".targetG", ".knots", ".slots", ".people", "Real.rpow", "∏", "sInf"))
            and all(t in compiled.get("value", "") for t in (".revenueRisk", "sInf")))


def source(reference, compiled):
    if not applicable(reference, compiled):
        raise ValueError("expected a reach curve with a binomial tail calibration")
    return _PROOF


_PROOF = """
open WholeReference
open scoped BigOperators
namespace Advertising

private theorem expEq (z : ℝ) : expReal z = Real.exp z := by
  have h : sSup (Set.range fun n : Nat =>
      ∑ k ∈ Finset.range n, |z|^k/(k.factorial:ℝ)) = Real.exp |z| := by
    rw [Real.exp_eq_exp_ℝ]
    apply IsLUB.csSup_eq _ (Set.range_nonempty _)
    apply isLUB_of_tendsto_atTop _ (NormedSpace.expSeries_div_hasSum_exp ℝ |z|).tendsto_sum_nat
    apply monotone_nat_of_le_succ
    intro n
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (by positivity)
  unfold expReal
  rw [h]
  split
  · rename_i hn
    rw [abs_of_neg hn,Real.exp_neg,inv_inv]
  · rename_i hp
    rw [abs_of_nonneg (le_of_not_gt hp)]
private theorem powEq {b : ℝ} (hb : 0 ≤ b) (s : ℝ) : powReal b s = b ^ s := by
  rcases eq_or_lt_of_le hb with e|e
  · subst b
    by_cases h : s = 0
    · simp [powReal,h]
    · simp [powReal,h,Real.zero_rpow h]
  have g : IsGreatest {v : ℝ | expReal v ≤ b} (Real.log b) := by
    constructor
    · change expReal (Real.log b) ≤ b
      rw [expEq,Real.exp_log e]
    · intro t h
      change expReal t ≤ b at h
      rw [expEq] at h
      apply Real.exp_le_exp.mp
      rwa [Real.exp_log e]
  rw [powReal,if_neg e.ne',g.csSup_eq,expEq,Real.rpow_def_of_pos e,mul_comm]

private theorem chooseProd (n k : Nat) :
    (∏ i : Fin k, ((n-i.val : Nat):ℝ)/((i.val+1:Nat):ℝ)) = (n.choose k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih,← mul_div_assoc, div_eq_iff (by positivity)]
    exact_mod_cast (Nat.choose_succ_right_eq n k).symm

private theorem tail (n : Nat) {g : ℝ} (lo : 1 ≤ g) (hi : g ≤ n) :
    ((∑ j : Fin (n+1), (n.choose j.val:ℝ) *
      max 0 (min 1 ((j.val:ℝ)+1-((n:ℝ)+g)/2))) / (2:ℝ)^n) = tailBound n g := by
  unfold tailBound
  rw [add_comm g]
  dsimp only
  let x := ((n:ℝ)+g)/2
  let f := Nat.floor x
  have low : (f:ℝ) ≤ x := Nat.floor_le (by dsimp only [x]; linarith)
  have high : x < (f:ℝ)+1 := Nat.lt_floor_add_one x
  have fn : f ≤ n := Nat.floor_le_of_le (by dsimp only [x]; linarith)
  congr 1
  rw [Fin.sum_univ_eq_sum_range
    (fun j => (n.choose j:ℝ)*max 0 (min 1 ((j:ℝ)+1-x))) (n+1)]
  have e : (1-x+f)*(n.choose f:ℝ) =
      ∑ j ∈ Finset.range (n+1), if j = f then (1-x+f)*(n.choose j:ℝ) else 0 := by
    rw [Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr (by omega))]
  rw [e,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j f with hj|hj|hj
  · have a : (j:ℝ)+1 ≤ f := by exact_mod_cast hj
    rw [if_neg hj.ne,if_neg (not_lt.mpr hj.le),max_eq_left (min_le_of_right_le (by linarith))]
    ring
  · subst j
    rw [if_pos rfl,if_neg (lt_irrefl _),min_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  · have a : (f:ℝ)+1 ≤ j := by exact_mod_cast hj
    rw [if_neg hj.ne',if_pos hj,min_eq_left (by linarith),max_eq_right zero_le_one]
    ring

private theorem calibration (n : Nat) (risk : ℝ) :
    (if risk < 1/(2:ℝ)^n then (n:ℝ) else
      sInf {g : ℝ | g ≥ 1 ∧ g ≤ n ∧
        (∑ j : Fin (n+1), (∏ i : Fin j.val, ((n-i.val:Nat):ℝ)/((i.val+1:Nat):ℝ)) *
         max 0 (min 1 ((j.val:ℝ)+1-((n:ℝ)+g)/2))) / (2:ℝ)^n ≤ risk}) = calibrated n risk := by
  simp only [chooseProd,calibrated]
  split
  · rfl
  congr 1
  ext g
  simp only [Set.mem_setOf_eq,ge_iff_le]
  exact ⟨fun h => ⟨h.1,h.2.1,by rw [← tail n h.1 h.2.1]; exact h.2.2⟩,
    fun h => ⟨h.1,h.2.1,by rw [tail n h.1 h.2.1]; exact h.2.2⟩⟩
variable {p : GParam} (d : GInput p)
private def y (v : Viewer p) (s a : ℝ) :=
  let pop := (d.people v:ℝ)
  pop * (1 - Real.rpow (1-1/pop+Real.rpow (1-a) d.slots/pop) s)

private theorem curve (hd : (gold p).accepts d) (j : Guarantee p) (v : Viewer p)
    (hv : v ∈ d.targetG j) (i : Knot p) (s : ℝ) :
    reachCurve d v s (d.knots v i) = y d v s (d.knots v i) := by
  obtain ⟨h,_,_,hm,h0,h1⟩ := (hd.2.2.2.2.2 v).2 j hv
  have hs : d.knots v i ≤ 1 := (hm.monotone (Fin.le_last i)).trans h1.le
  have b := sub_nonneg.mpr hs
  have pos : 0 < (d.people v:ℝ) := by exact_mod_cast h
  have one : 1/(d.people v:ℝ) ≤ 1 := by
    rw [div_le_iff pos,one_mul]
    exact_mod_cast h
  have he := add_nonneg (sub_nonneg.mpr one)
    (div_nonneg (Real.rpow_nonneg b d.slots) pos.le)
  dsimp only [reachCurve,y]
  rw [powEq b,powEq he,mul_sub,mul_one]
  <;> rfl

private def line (v : Viewer p) (k : Piece p) (a t : ℝ) :=
  let l := d.knots v k.castSucc
  let u := d.knots v k.succ
  let m := d.mean v
  let w := d.width v
  let slope := fun z => (y d v (m+w) z-y d v (m-w) z)/(2*w)
  let inter := fun z => (y d v (m-w) z*(m+w)-y d v (m+w) z*(m-w))/(2*w)
  let aa := (slope u-slope l)/(u-l)
  let ab := (u*slope l-l*slope u)/(u-l)
  let ba := (inter u-inter l)/(u-l)
  let bb := (u*inter l-l*inter u)/(u-l)
  (((m*aa+ba)*a + m*ab) + bb) - (aa*a+ab)*t

private theorem converted (hd : (gold p).accepts d) (j : Guarantee p) (v : Viewer p)
    (hv : v ∈ d.targetG j) (k : Piece p) (a t : ℝ) :
    reachLine d v k (d.mean v - t) a = line d v k a t := by
  dsimp only [reachLine,line]
  simp only [curve d hd j v hv]
  ring

private theorem atMean (hd : (gold p).accepts d) (j : Guarantee p) (v : Viewer p)
    (hv : v ∈ d.targetG j) (k : Piece p) (a : ℝ) :
    reachLine d v k (d.mean v) a =
    (let l := d.knots v k.castSucc
     let u := d.knots v k.succ
     let m := d.mean v
     let w := d.width v
     let slope := fun z => (y d v (m+w) z-y d v (m-w) z)/(2*w)
     let inter := fun z => (y d v (m-w) z*(m+w)-y d v (m+w) z*(m-w))/(2*w)
     ((m*((slope u-slope l)/(u-l))+(inter u-inter l)/(u-l))*a +
        m*((u*slope l-l*slope u)/(u-l))) + (u*inter l-l*inter u)/(u-l)) := by
  simpa only [line,mul_zero,sub_zero] using converted d hd j v hv k a 0
private theorem bounds {t : Prop} [Decidable t] (v : ℝ) :
    (if t then (v ≥ 0 ∧ v ≤ 1) else v = 0) ↔
      (t → 0 ≤ v ∧ v ≤ 1) ∧ (¬ t → v = 0) := by
  by_cases h : t <;> simp [h]
private theorem mask {I : Type} [Fintype I] {f : I → Prop} [DecidablePred f]
    (u : I → ℝ) (h : ∀ j, ¬ f j → u j = 0) :
    (∑ j, if f j then u j else 0) = ∑ j, u j := by
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  · exact (h j ‹_›).symm

private def pack (x : Decision p) :=
  (x.toPlan,(x.x,x.h,x.m),(x.hDelivery,x.mDelivery),(x.hReach,x.mReach))
end Advertising
open Advertising

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 2200000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : Decision p), (gold p).accepts d →
         ((gold p).feasible d x ↔ (submitted p).feasible d (pack x)))
         (cost : ∀ d (x : Decision p), (gold p).value d x = (submitted p).value d (pack x)) =>
         ?_) ?rows ?cost
    case cost =>
      intro d x
      dsimp only [pack,gold,WholeReference.model,submitted]
      simp only [calibration]
      ring
    case rows =>
      intro d x hd
      dsimp only [pack,gold,WholeReference.model,submitted,revenue,promises]
      simp only [calibration,bounds]
      have use (v : Viewer p)
          (hg : ∀ j, v ∉ d.targetG j → x.guaranteed v j = 0)
          (hs : ∀ w, v ∉ d.targetS w → x.spot v w = 0) :=
        congrArg₂ (· + ·) (mask (x.guaranteed v) hg) (mask (x.spot v) hs)
      constructor
      · rintro ⟨⟨mx,rev⟩,g,h⟩
        refine ⟨fun j v => (h v).1 j,fun w v => (h v).2.1 w,
          fun w v hv => ((rev w).2.2 v hv).1,fun j => ⟨(g j).2.2.1,(g j).2.2.2.1⟩,
          fun j v hv => ((g j).2.2.2.2 v hv).1,?_,mx,
          fun w => (rev w).1,fun w v hv => ((rev w).2.2 v hv).2,fun w => (rev w).2.1,
          fun j => ⟨(g j).1,(g j).2.1⟩,fun j v hv => ((g j).2.2.2.2 v hv).2.1,?_⟩
        · intro v
          exact le_trans (le_of_eq (use v (fun j => ((h v).1 j).2)
            (fun w => ((h v).2.1 w).2))) (h v).2.2
        · intro j v hv k
          have e := ((g j).2.2.2.2 v hv).2.2 k
          rw [converted d hd j v hv,atMean d hd j v hv] at e
          exact e
      · rintro ⟨hg,hs,lo,nonneg,dl,cap,mx,rv,su,bu,gg,du,lines⟩
        refine ⟨⟨mx,fun w => ⟨rv w,bu w,fun v hv => ⟨lo w v hv,su w v hv⟩⟩⟩,?_,?_⟩
        · intro j
          refine ⟨(gg j).1,(gg j).2,(nonneg j).1,(nonneg j).2,?_⟩
          intro v hv
          refine ⟨dl j v hv,du j v hv,?_⟩
          intro k
          rw [converted d hd j v hv,atMean d hd j v hv]
          exact lines j v hv k
        · intro v
          refine ⟨fun j => hg j v,fun w => hs w v,?_⟩
          exact le_trans (le_of_eq (use v (fun j => (hg j v).2)
            (fun w => (hs w v).2)).symm) (cap v)
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d hd x h => ⟨pack x,(rows d x hd).mp h,rfl,(cost d x).symm⟩
    · rintro d hd ⟨x,⟨a,b,c⟩,⟨e,f⟩,⟨g,k⟩⟩ h
      let z : Decision p := ⟨x,a,b,c,e,g,f,k⟩
      exact ⟨z,(rows d z hd).mpr h,rfl,cost d z⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
end
"""
