import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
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
-- import Mathlib.Analysis.SpecialFunctions.Exponential
-- import Mathlib.Analysis.SpecialFunctions.Pow.Real
-- import Mathlib.Topology.Algebra.Order.Compact
-- import Mathlib.Tactic.FieldSimp
-- import Mathlib.Tactic.Positivity
open WholeReference Set Filter
open scoped BigOperators
namespace Advertising
theorem expEq (z : ℝ) : expReal z = Real.exp z := by
  let f : ℕ → ℝ := fun k => |z|^k/(k.factorial:ℝ)
  have hs : HasSum f (Real.exp |z|) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  have nn (k : ℕ) : 0 ≤ f k := div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)
  have mm : Monotone (fun n => ∑ k in Finset.range n, f k) :=
    fun a b h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun k _ _ => nn k)
  have e : sSup (Set.range fun n => ∑ k in Finset.range n, f k) = Real.exp |z| :=
    tendsto_nhds_unique (tendsto_atTop_ciSup mm
      ⟨Real.exp |z|,fun _ ⟨n,h⟩ => h ▸ (le_of_tendsto_of_tendsto tendsto_const_nhds hs.tendsto_sum_nat ((eventually_ge_atTop n).mono (fun _ he => mm he)))⟩)
      hs.tendsto_sum_nat
  unfold expReal
  dsimp only [f] at e
  rw [e]
  split <;> rename_i h
  · rw [abs_of_neg h,Real.exp_neg,inv_inv]
  · rw [abs_of_nonneg (le_of_not_gt h)]
theorem powEq (x y : ℝ) (h : 0 ≤ x) : powReal x y = Real.rpow x y := by
  unfold powReal
  rcases h.eq_or_lt with e|e
  · subst x
    by_cases u : y=0
    · simp [u]
    · simp [u, Real.zero_rpow u]
  have l : sSup {v : ℝ | expReal v ≤ x} = Real.log x := by
    apply IsGreatest.csSup_eq
    exact ⟨by simp [expEq,Real.exp_log e],fun v hv =>
      (Real.exp_le_exp.mp (by rw [Real.exp_log e,←expEq];exact hv))⟩
  rw [if_neg e.ne',l,expEq,mul_comm]
  exact (Real.rpow_def_of_pos e _).symm
def fact (m : ℕ) := ∏ i : Fin m, ((i.val:ℝ)+1)
theorem factEq (m : ℕ) : fact m = (m.factorial:ℝ) := by
  induction m with
  | zero => simp [fact]
  | succ m h =>
    unfold fact at *
    rw [Fin.prod_univ_castSucc,Nat.factorial_succ,Nat.cast_mul]
    simp [h,mul_comm]
theorem chooseEq (n k : ℕ) (hk : k ≤ n) :
    fact n / (fact k * fact (n-k)) = n.choose k := by
  simp only [factEq]
  rw [div_eq_iff (by positivity)]
  exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk).symm.trans (mul_assoc _ _ _)
def smooth (n : ℕ) (g : ℝ) :=
  (∑ i : Fin (n+1), fact n / (fact i.val * fact (n-i.val)) *
    max 0 (min 1 ((1+(i.val:ℝ))-((n:ℝ)+g)/2)))/(2:ℝ)^n
theorem smoothEq (n : ℕ) (g : ℝ) (hg : 1 ≤ g) (hu : g ≤ n) :
    smooth n g = tailBound n g := by
  let x := (g+(n:ℝ))/2
  let k := Nat.floor x
  have hx : 0 ≤ x := by dsimp only [x];linarith
  have hlo : (k:ℝ) ≤ x := Nat.floor_le hx
  have hhi : x < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : k ≤ n := by
    exact_mod_cast (show (k:ℝ) ≤ n by apply le_trans hlo;dsimp only [x];linarith)
  have e (i : Fin (n+1)) :
      fact n / (fact i.val * fact (n-i.val)) *
        max 0 (min 1 ((1+(i.val:ℝ))-((n:ℝ)+g)/2)) =
      (if k=i.val then (1-x+k)*n.choose k else 0) + (if k < i.val then (n.choose i.val:ℝ) else 0) := by
    rw [chooseEq _ _ (by omega),add_comm (n:ℝ) g]
    rcases lt_trichotomy k i.val with l|l|l
    · have a : (k:ℝ)+1 ≤ i.val := by exact_mod_cast l
      rw [if_neg l.ne,if_pos l,min_eq_left (by change (1:ℝ) ≤ 1+i.val-x;linarith),
          max_eq_right zero_le_one,zero_add,mul_one]
    · rw [if_pos l,if_neg (not_lt_of_ge l.ge),←l,min_eq_right (by change 1+(k:ℝ)-x ≤ 1;linarith),
        max_eq_right (by change (0:ℝ) ≤ 1+k-x;linarith)]
      change _ * (1+(k:ℝ)-x) = _;ring
    · have a : (i.val:ℝ)+1 ≤ k := by exact_mod_cast l
      rw [if_neg l.ne',if_neg (not_lt_of_ge l.le),
        max_eq_left (le_trans (min_le_right _ _) (by change 1+(i.val:ℝ)-x ≤ 0;linarith)),mul_zero,zero_add]
  unfold smooth tailBound
  simp only [e,Finset.sum_add_distrib,Fin.sum_univ_eq_sum_range]
  rw [Fin.sum_univ_eq_sum_range (fun i => if k=i then (1-x+k)*(n.choose k:ℝ) else 0),
    Fin.sum_univ_eq_sum_range (fun i => if k<i then (n.choose i:ℝ) else 0),
    Finset.sum_ite_eq,if_pos (Finset.mem_range.mpr (Nat.lt_succ.mpr hk))]
theorem last (n : ℕ) : smooth n n = 1/(2:ℝ)^n := by
  have e (i : Fin (n+1)) :
      fact n / (fact i.val * fact (n-i.val)) *
        max 0 (min 1 ((1+(i.val:ℝ))-((n:ℝ)+n)/2)) =
      (if i=Fin.last n then (1:ℝ) else 0) := by
    rw [chooseEq _ _ (by omega)]
    by_cases h : i=Fin.last n
    · subst i
      simp [show 1+(n:ℝ)-(n+n)/2=1 by ring]
    · have a : (i.val:ℝ)+1 ≤ n := by
        have t : i.val≠n := fun l => h (Fin.ext l)
        exact_mod_cast (show i.val+1≤n by omega)
      rw [if_neg h,max_eq_left (le_trans (min_le_right _ _) (by linarith)),mul_zero]
  simp only [smooth,e,Finset.sum_ite_eq',Finset.mem_univ,if_true]
def stated (n : ℕ) (r g : ℝ) :=
  if r < 1 / (2:ℝ)^n then g=(n:ℝ) else
    (1 ≤ g ∧ g ≤ (n:ℝ)) ∧ smooth n g ≤ r ∧
      ∀ a, 1 ≤ a ∧ a < g → smooth n a > r
theorem calibration (n : ℕ) (hn : 0 < n) (r g : ℝ) :
    stated n r g ↔ g=calibrated n r := by
  unfold stated calibrated
  by_cases h : r < 1 / (2:ℝ)^n
  · rw [if_pos h,if_pos h]
  rw [if_neg h,if_neg h]
  let s := Icc (1:ℝ) (n:ℝ) ∩ {a : ℝ| smooth n a ≤ r}
  have e : {g : ℝ | 1 ≤ g ∧ g ≤ n ∧ tailBound n g ≤ r} = s := by
    ext y
    change (1 ≤ y ∧ y ≤ (n:ℝ) ∧ tailBound n y ≤ r) ↔ (1 ≤ y ∧ y ≤ (n:ℝ)) ∧ smooth n y ≤ r
    constructor
    · rintro ⟨a,b,c⟩; exact ⟨⟨a,b⟩,by rw [smoothEq n y a b];exact c⟩
    · rintro ⟨⟨a,b⟩,c⟩; exact ⟨a,b,by rw [←smoothEq n y a b];exact c⟩
  rw [e]
  have cont : Continuous (smooth n) := by
    unfold smooth
    apply Continuous.div_const
    apply continuous_finset_sum
    intro i _
    exact continuous_const.mul (continuous_const.max
      (continuous_const.min (continuous_const.sub ((continuous_const.add continuous_id).div_const _))))
  have compact : IsCompact s := isCompact_Icc.inter_right (isClosed_le cont continuous_const)
  have ne : s.Nonempty := ⟨n,⟨by exact_mod_cast hn,le_rfl⟩,by
    change smooth n n ≤ r;rw [last];exact le_of_not_gt h⟩
  constructor
  · rintro ⟨a,b,c⟩
    exact (IsLeast.csInf_eq (s:=s) (a:=g) ⟨⟨a,b⟩,fun x hx =>
      le_of_not_gt (fun he => (not_lt_of_ge (show smooth n x ≤ r from hx.2)) (c x ⟨hx.1.1,he⟩))⟩).symm
  · rintro rfl
    have h' := compact.sInf_mem ne
    refine ⟨h'.1,h'.2,?_⟩
    rintro y ⟨a,b⟩
    exact lt_of_not_ge (fun c => (not_lt_of_ge
      (csInf_le compact.bddBelow (show y ∈ s from ⟨⟨a,b.le.trans h'.1.2⟩,c⟩))) b)

variable {p : Parameter} (d : Input p)
def curve (v : Viewer p) (s a : ℝ) :=
  let P : ℝ := d.people v
  P-P*Real.rpow (1-1/P+Real.rpow (1-a) d.slots/P) s
def secant (v : Viewer p) (k : Piece p) (s a : ℝ) :=
  let lo := d.knots v k.castSucc
  let hi := d.knots v k.succ
  ((hi-a)*curve d v s lo+(a-lo)*curve d v s hi)/(hi-lo)
theorem curveEq (hd : (gold p).accepts d) (v : Viewer p) (j : Guarantee p)
    (hv : v ∈ d.targetG j) (s : ℝ) (l : Knot p) :
    reachCurve d v s (d.knots v l) = curve d v s (d.knots v l) := by
  obtain ⟨n,_,_,f,_,e⟩ := (hd.2.2.2.2.2 v).2 j hv
  have a : d.knots v l ≤ 1 := (f.monotone (Fin.le_last _)).trans_eq e
  have b := sub_nonneg.2 a
  have hn : 1 ≤ (d.people v:ℝ) := by exact_mod_cast n
  have h : 0 < (d.people v:ℝ) := lt_of_lt_of_le zero_lt_one hn
  have nn := sub_nonneg.2 ((div_le_one h).2 hn)
  unfold reachCurve curve
  simp only [powEq _ d.slots b]
  congr 2
  exact powEq _ s (add_nonneg nn (div_nonneg (Real.rpow_nonneg b d.slots) h.le))
theorem low (m t u v : ℝ) (ht : 0 < t) :
    ((m-t-(m-t))*v+(m+t-(m-t))*u)/(2*t) = u := by
  apply (div_eq_iff (by positivity)).2; ring
theorem middle (m t u v : ℝ) (ht : 0 < t) :
    ((m-(m-t))*v+(m+t-m)*u)/(2*t) = (u+v)/2 := by
  apply (div_eq_iff (by positivity)).2; ring
theorem lines (hd : (gold p).accepts d) (v : Viewer p) (j : Guarantee p)
    (hv : v ∈ d.targetG j) (k : Piece p) (a : ℝ) :
    reachLine d v k (d.mean v-d.width v) a = secant d v k (d.mean v-d.width v) a ∧
    reachLine d v k (d.mean v) a = (secant d v k (d.mean v-d.width v) a+
      secant d v k (d.mean v+d.width v) a)/2 := by
  have t := ((hd.2.2.2.2.2 v).2 j hv).2.1
  simp only [reachLine,curveEq d hd v j hv,secant,low _ _ _ _ t,middle _ _ _ _ t]
  constructor <;> ring
abbrev G (d : Input p) (j : Guarantee p) := calibrated (d.targetG j).card (d.deliveryRisk j)
abbrev H (d : Input p) (j : Guarantee p) := calibrated (d.targetG j).card (d.reachRisk j)
abbrev J (d : Input p) := calibrated p.segments d.revenueRisk
def pack (x : Decision p) (a : ℝ) (b c : Guarantee p → ℝ) : (submitted p).Raw d :=
  (x.toPlan,x.x,x.h,x.m,x.hDelivery,x.mDelivery,x.hReach,x.mReach,a,b,c)
def unpack (x : (submitted p).Raw d) : Decision p :=
  ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1⟩
def target (x : Decision p) : Decision p :=
  { x with guaranteed := fun v j => if v ∈ d.targetG j then x.guaranteed v j else 0,
           spot := fun v w => if v ∈ d.targetS w then x.spot v w else 0 }
abbrev Knots :=
  ∀ v, (∃ j,v ∈ d.targetG j) → d.knots v 0=0 ∧ d.knots v (Fin.last _)=1 ∧
    ∀ k : Piece p,d.knots v k.castSucc < d.knots v k.succ
abbrev Rows (x : Decision p) :=
  ((∀ v j, v ∈ d.targetG j → (0 ≤ x.guaranteed v j ∧ x.guaranteed v j ≤ 1) ∧
      0 ≤ x.mDelivery v j) ∧
    (∀ v w, v ∈ d.targetS w → (0 ≤ x.spot v w ∧ x.spot v w ≤ 1) ∧ 0 ≤ x.m v w) ∧
    (∀ j,0 ≤ x.hDelivery j ∧ 0 ≤ x.hReach j)) ∧
  (∀ v, (∑ j, if v ∈ d.targetG j then x.guaranteed v j else 0) +
     (∑ w, if v ∈ d.targetS w then x.spot v w else 0) ≤ 1) ∧
  (∀ v, (∑ w, if v ∈ d.targetS w then x.m v w else 0) ≤ x.x) ∧
  (∀ w, x.h w ≤ ∑ v, if v ∈ d.targetS w then x.m v w + d.slots*d.rate v w*
      x.spot v w*(d.mean v-d.width v) else 0) ∧
  (∀ v w, v ∈ d.targetS w → x.m v w ≤ d.slots*d.rate v w*d.width v*x.spot v w) ∧
  (∀ w,x.h w ≤ d.budget w) ∧
  (∀ j, (∑ v, if v ∈ d.targetG j then d.slots*d.mean v*x.guaranteed v j-x.mDelivery v j else 0) -
    G d j*x.hDelivery j ≥ d.demand j) ∧
  (∀ v j, v ∈ d.targetG j → x.hDelivery j + x.mDelivery v j ≥ d.slots*d.width v*x.guaranteed v j) ∧
  (∀ j, (∑ v, if v ∈ d.targetG j then x.mReach v j else 0)-H d j*x.hReach j ≥ d.reach j) ∧
  (∀ v j k, v ∈ d.targetG j →
    x.mReach v j-x.hReach j ≤ secant d v k (d.mean v-d.width v) (x.guaranteed v j) ∧
    x.mReach v j ≤ (secant d v k (d.mean v-d.width v) (x.guaranteed v j) +
      secant d v k (d.mean v+d.width v) (x.guaranteed v j))/2)
theorem decode (hd : (gold p).accepts d) (x : Decision p) (a : ℝ) (b c : Guarantee p → ℝ) :
    (submitted p).feasible d (pack d x a b c) ↔ a=J d ∧ b=G d ∧ c=H d ∧ Rows d x := by
  have knots : Knots d := by
    rintro v ⟨j,h⟩
    obtain ⟨_,_,_,f,e,g⟩ := (hd.2.2.2.2.2 v).2 j h
    exact ⟨e,g,fun k => f (Fin.castSucc_lt_succ _)⟩
  have card (j : Guarantee p) := Finset.card_pos.mpr (hd.2.2.2.2.1 j).1
  constructor
  · rintro ⟨⟨u,v⟩,_,r⟩
    have ha := (calibration _ hd.1 _ a).mp u
    have hb : b = G d := funext fun j => (calibration _ (card j) _ (b j)).mp (v j).1
    have hc : c = H d := funext fun j => (calibration _ (card j) _ (c j)).mp (v j).2
    subst b; subst c
    exact ⟨ha,rfl,rfl,r⟩
  · rintro ⟨rfl,rfl,rfl,h⟩
    exact ⟨⟨(calibration _ hd.1 _ _).mpr rfl,fun j =>
       ⟨(calibration _ (card j) _ _).mpr rfl,(calibration _ (card j) _ _).mpr rfl⟩⟩,knots,h⟩

theorem target_id (x : Decision p) (h : (gold p).feasible d x) : target d x=x := by
  have g : (fun v j => if v ∈ d.targetG j then x.guaranteed v j else 0) = x.guaranteed := by
    funext v j
    split; rfl
    exact ((h.2.2 v).1 j |>.2 (by assumption)).symm
  have f : (fun v w => if v ∈ d.targetS w then x.spot v w else 0) = x.spot := by
    funext v w
    split; rfl
    exact ((h.2.2 v).2.1 w |>.2 (by assumption)).symm
  unfold target
  rw [g,f]
theorem gross (x : Decision p) (w : Spot p) :
    x.h w ≤ (∑ v, if v ∈ d.targetS w then x.m v w + d.slots*d.rate v w*
      x.spot v w*(d.mean v-d.width v) else 0) ↔
    x.h w-(∑ v ∈ d.targetS w,x.m v w) ≤
      ∑ v ∈ d.targetS w,d.slots*d.rate v w*(d.mean v-d.width v)*(target d x).spot v w := by
  rw [Finset.sum_ite_mem, Finset.univ_inter,Finset.sum_add_distrib,sub_le_iff_le_add']
  have eq : (∑ v ∈ d.targetS w,d.slots*d.rate v w*x.spot v w*(d.mean v-d.width v)) =
      ∑ v ∈ d.targetS w,d.slots*d.rate v w*(d.mean v-d.width v)*(target d x).spot v w := by
    apply Finset.sum_congr rfl
    intro v hv
    simp only [target,if_pos hv]
    ring
  rw [eq]
theorem deliver (x : Decision p) (j : Guarantee p) :
    (∑ v, if v ∈ d.targetG j then d.slots*d.mean v*x.guaranteed v j-x.mDelivery v j else 0) =
    (∑ v ∈ d.targetG j,d.slots*d.mean v*(target d x).guaranteed v j)-
      ∑ v ∈ d.targetG j,x.mDelivery v j := by
  rw [Finset.sum_ite_mem, Finset.univ_inter,Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun v h => by simp only [target,if_pos h]
theorem equivalence (hd : (gold p).accepts d) (x : Decision p) :
    Rows d x ↔ (gold p).feasible d (target d x) := by
  simp only [Rows,gross,deliver]
  simp only [Finset.sum_ite_mem,Finset.univ_inter]
  have tg (v j) (h : v ∈ d.targetG j) : (target d x).guaranteed v j = x.guaranteed v j :=
    if_pos h
  have ts (v w) (h : v ∈ d.targetS w) : (target d x).spot v w = x.spot v w := if_pos h
  constructor
  · rintro ⟨⟨g,s,n⟩,c,b,f,k,w,m,v,z,r⟩
    refine ⟨⟨b,fun i => ⟨f i,w i,?_⟩⟩,fun j => ⟨m j,z j,(n j).1,(n j).2,?_⟩,fun u =>
      ⟨fun j => ⟨fun h => (tg u j h).symm ▸ (g u j h).1,fun h => if_neg h⟩,
       fun i => ⟨fun h => (ts u i h).symm ▸ (s u i h).1,fun h => if_neg h⟩,c u⟩⟩
    · intro u h
      rw [ts u i h]
      exact ⟨(s u i h).2,k u i h⟩
    · intro u h
      refine ⟨(g u j h).2,?_,?_⟩
      · rw [tg u j h];exact v u j h
      · intro l
        obtain ⟨a,b'⟩ := lines d hd u j h l (x.guaranteed u j)
        simp only [tg u j h,a,b']
        exact r u j l h
  · rintro ⟨⟨b,f⟩,g,t⟩
    refine ⟨⟨?_,?_,fun j => ⟨(g j).2.2.1,(g j).2.2.2.1⟩⟩,
      fun u => (t u).2.2,b,fun w => (f w).1,?_,fun w => (f w).2.1,fun j => (g j).1,?_,
      fun j => (g j).2.1,?_⟩
    · intro u j h
      exact ⟨by simpa only [tg u j h] using ((t u).1 j).1 h,((g j).2.2.2.2 u h).1⟩
    · intro u w h
      exact ⟨by simpa only [ts u w h] using ((t u).2.1 w).1 h,((f w).2.2 u h).1⟩
    · intro u w h
      simpa only [ts u w h] using ((f w).2.2 u h).2
    · intro u j h
      simpa only [tg u j h] using ((g j).2.2.2.2 u h).2.1
    · intro u j l h
      obtain ⟨a,b'⟩ := lines d hd u j h l (x.guaranteed u j)
      simpa only [tg u j h,a,b'] using ((g j).2.2.2.2 u h).2.2 l
def observed (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ :=
  { submitted p with observe := fun d x => (target d (unpack d x)).toPlan }
theorem score (x : Decision p) :
    (submitted p).value d (pack d x (J d) (G d) (H d))=(gold p).value d (target d x) := by
  change (∑ w,x.h w)-J d*x.x = -J d*x.x+∑ w,x.h w
  ring
end Advertising
open Advertising
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (observed p) := by
  apply PlanGraph.equivalentOfTransfers (a:=gold p) (b:=observed p) rfl
  · intro d hd x h
    have e := target_id d x h
    have f : Rows d x := (equivalence d hd x).2 (by rw [e];exact h)
    refine ⟨_,(Advertising.decode d hd x (J d) (G d) (H d)).2 ⟨rfl,rfl,rfl,f⟩,
      congrArg Decision.toPlan e,?_⟩
    exact (score d x).trans (congrArg ((gold p).value d) e)
  · rintro d hd ⟨u,v,w,x,y,z,t,j,a,b,c⟩ h
    let m : Decision p := ⟨u,v,w,x,y,t,z,j⟩
    obtain ⟨ha,hb,hc,f⟩ := (Advertising.decode d hd m a b c).1 h
    subst a;subst b;subst c
    exact ⟨target d m,(equivalence d hd m).1 f,rfl,(score d m).symm⟩
end
#print axioms Advertising.calibration
#print axioms Advertising.lines
#print axioms Advertising.equivalence
#print axioms Advertising.decode
#print axioms effective

#check effective

#check Advertising.calibration
#check Advertising.lines
#check Advertising.equivalence
#check Advertising.decode
#check effective
