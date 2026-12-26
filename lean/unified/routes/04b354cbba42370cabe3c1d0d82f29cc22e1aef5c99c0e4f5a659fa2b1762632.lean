import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Order.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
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
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := AllocationVariants.model .divisible p
-- import Mathlib.Topology.Instances.ENNReal
-- import Mathlib.Topology.Algebra.InfiniteSum.Real
-- import Mathlib.Topology.Algebra.InfiniteSum.Ring
-- import Mathlib.Topology.Algebra.Order.Compact
-- import Mathlib.Topology.MetricSpace.Lipschitz
open AllocationVariants Set
open scoped BigOperators
namespace Routes
abbrev Good (f : ℝ → ℝ) :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → f x ≤ f y ∧ f y ≤ f x + (y-x)
theorem cont {f : ℝ → ℝ} (h : Good f) : ContinuousOn f (Ici 0) := by
  have l : LipschitzOnWith 1 f (Ici 0) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    have aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
        f a - f b ≤ |a-b| := by
      rcases le_total a b with e|e
      · exact (sub_nonpos.mpr (h a b ha e).1).trans (abs_nonneg _)
      · exact le_trans (by linarith [(h b a hb e).2] : f a-f b ≤ a-b) (le_abs_self _)
    rw [Real.dist_eq,Real.dist_eq]
    simp only [NNReal.coe_one,one_mul,abs_sub_le_iff]
    exact ⟨aux x y hx hy,by rw [abs_sub_comm]; exact aux y x hy hx⟩
  exact l.continuousOn
variable {n : ℕ} (d : Input n)
theorem seriesSum (hd : accepts d) (f : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ d.mass k) : HasSum f (series f) := by
  have bound (m : ℕ) : (∑ k in Finset.range m, f k) ≤ 1 := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_le_sum (fun k _ => (hf k.val).2)).trans (hd.2.2.2.2.2.1 m)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => (hf k).1)]
  unfold series
  simp only [Fin.sum_univ_eq_sum_range]
  exact tendsto_atTop_ciSup (fun a b h => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono h) (fun k _ _ => (hf k).1)) ⟨1, fun _ ⟨m,e⟩ => e ▸ bound m⟩
theorem mass (hd : accepts d) : HasSum d.mass 1 := by
  simpa only [hd.2.2.2.2.2.2.1] using seriesSum d hd d.mass
    (fun k => ⟨hd.2.2.2.2.1 k,le_rfl⟩)
abbrev Prob (x : ℝ) := 0 ≤ x ∧ x ≤ 1
theorem expect (hd : accepts d) (f : ℕ → ℝ) (h : ∀ k, Prob (f k)) :
    Prob (series (fun k => d.mass k * f k)) ∧
    HasSum (fun k => d.mass k * f k) (series (fun k => d.mass k * f k)) := by
  have e (k : ℕ) := hd.2.2.2.2.1 k
  have aux (k : ℕ) := And.intro (mul_nonneg (e k) (h k).1)
    (mul_le_of_le_one_right (e k) (h k).2)
  have y := seriesSum d hd _ aux
  exact ⟨⟨hasSum_le (fun k => (aux k).1) (hasSum_zero) y,hasSum_le (fun k => (aux k).2) y (mass d hd)⟩,y⟩
theorem expectGood (hd : accepts d) (f : ℕ → ℝ → ℝ) (h : ∀ k x, 0 ≤ x → Prob (f k x))
    (g : ∀ k, Good (f k)) : Good (fun x => series (fun k => d.mass k * f k x)) := by
  intro x y hx hy
  have a := (expect d hd _ (fun k => h k x hx)).2
  have b := (expect d hd _ (fun k => h k y (hx.trans hy))).2
  have e (k : ℕ) := hd.2.2.2.2.1 k
  constructor
  · exact hasSum_le (fun k => mul_le_mul_of_nonneg_left (g k x y hx hy).1 (e k)) a b
  · have t := a.add ((mass d hd).mul_right (y-x))
    rw [one_mul] at t
    apply hasSum_le _ b t
    intro k
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (g k x y hx hy).2 (e k)
def demand (k : ℕ) : ℝ := k+1
theorem dem (k : ℕ) : 1 ≤ demand k := le_add_of_nonneg_left (Nat.cast_nonneg _)
theorem pos (k : ℕ) : 0 < demand k := lt_of_lt_of_le zero_lt_one (dem k)
def terminal (k : ℕ) (q : ℝ) := min q (demand k) / demand k
theorem terminalProb (k : ℕ) (q : ℝ) (h : 0 ≤ q) : Prob (terminal k q) :=
  ⟨div_nonneg (le_min h (pos k).le) (pos k).le,(div_le_one (pos k)).2 (min_le_right _ _)⟩
theorem terminalGood (k : ℕ) : Good (terminal k) := by
  intro x y hx hy
  constructor
  · exact div_le_div_of_nonneg_right (min_le_min_right _ hy) (pos k).le
  · unfold terminal
    apply sub_le_iff_le_add'.1
    rw [← sub_div]
    have e := min_le_min_right (demand k) hy
    apply le_trans (div_le_self (sub_nonneg.2 e) (dem k))
    by_cases h : x ≤ demand k
    · rw [min_eq_left h];exact sub_le_sub_right (min_le_left _ _) _
    · rw [min_eq_right (le_of_not_ge h), min_eq_right (le_trans (le_of_not_ge h) hy),sub_self]
      exact sub_nonneg.2 hy
variable (rule : AllocationRule)
def offer (f : ℝ → ℝ) (k : ℕ) (q x : ℝ) := min (x/demand k) (f (q-x))
def optimum (rule : AllocationRule) (f : ℝ → ℝ) (k : ℕ) (q : ℝ) :=
  sSup {v : ℝ | ∃ x, allowed rule q (demand k) x ∧ v = offer f k q x}
abbrev MaxAt (rule : AllocationRule) (f : ℝ → ℝ) (k : ℕ) (q v : ℝ) :=
  (∃ x, allowed rule q (demand k) x ∧ v = offer f k q x) ∧
    ∀ x, allowed rule q (demand k) x → offer f k q x ≤ v
theorem maxEq {rule : AllocationRule} (f : ℝ → ℝ) (k : ℕ) (q v : ℝ) (h : MaxAt rule f k q v) :
    optimum rule f k q = v := by
  apply IsGreatest.csSup_eq
  exact ⟨h.1,fun a ⟨x,hx,e⟩ => e.symm ▸ h.2 x hx⟩
theorem attain (f : ℝ → ℝ) (h : rule = .divisible → Good f) (k : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    MaxAt rule f k q (optimum rule f k q) := by
  suffices ∃ v, MaxAt rule f k q v by
    obtain ⟨v,he⟩ := this
    rw [maxEq f _ _ _ he];exact he
  cases rule with
  | divisible =>
    let s := Icc 0 (min q (demand k))
    have hf : ContinuousOn (offer f k q) s :=
      by
        have cf : ContinuousOn (fun x => f (q-x)) s := (cont (h rfl)).comp
          (continuousOn_const.sub continuousOn_id)
          (fun x hx => sub_nonneg.mpr (hx.2.trans (min_le_left _ _)))
        rw [continuousOn_iff_continuous_restrict] at cf ⊢
        exact (continuous_subtype_val.div_const _).min cf
    obtain ⟨x,hx,e⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0,left_mem_Icc.mpr (le_min hq (pos k).le)⟩ hf
    exact ⟨_,⟨x,⟨hx.1,hx.2,trivial⟩,rfl⟩,fun y hy => e ⟨hy.1,hy.2.1⟩⟩
  | wholeUnits =>
    let s := (Finset.range (k+2)).filter (fun j : ℕ => (j:ℝ) ≤ min q (demand k))
    have hs : s.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by simpa using le_min hq (pos k).le⟩⟩
    obtain ⟨j,hj,e⟩ := Finset.exists_max_image s (fun m => offer f k q m) hs
    refine ⟨_,⟨j,⟨Nat.cast_nonneg _,(Finset.mem_filter.mp hj).2,⟨j,rfl⟩⟩,rfl⟩,?_⟩
    rintro x ⟨_,a,u,rfl⟩
    have hb : (u:ℝ) ≤ k+1 := a.trans (min_le_right _ _)
    have hu : u ≤ k+1 := by exact_mod_cast hb
    exact e u (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),a⟩)
theorem valueProb (f : ℝ → ℝ) (h : rule = .divisible → Good f)
    (hf : ∀ x, 0 ≤ x → Prob (f x)) (k : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    Prob (optimum rule f k q) := by
  obtain ⟨x,hx,e⟩ := (attain rule f h k q hq).1
  rw [e]
  have a := hf (q-x) (sub_nonneg.mpr (hx.2.1.trans (min_le_left _ _)))
  exact ⟨le_min (div_nonneg hx.1 (pos k).le) a.1,(min_le_right _ _).trans a.2⟩
theorem valueGood (f : ℝ → ℝ) (h : Good f) (k : ℕ) : Good (optimum .divisible f k) := by
  intro x y hx hxy
  obtain ⟨⟨a,ha,ea⟩,ma⟩ := attain .divisible f (fun _ => h) k x hx
  obtain ⟨⟨b,hb,eb⟩,mb⟩ := attain .divisible f (fun _ => h) k y (hx.trans hxy)
  constructor
  · rw [ea]
    exact (min_le_min le_rfl (h (x-a) (y-a) (sub_nonneg.mpr
      (ha.2.1.trans (min_le_left _ _))) (sub_le_sub_right hxy _)).1).trans
      (mb a ⟨ha.1,ha.2.1.trans (min_le_min_right _ hxy),trivial⟩)
  · rw [eb]
    let u := min b x
    have hu : 0 ≤ u := le_min hb.1 hx
    have ux : u ≤ x := min_le_right _ _
    have ub : u ≤ b := min_le_left _ _
    have by' : b ≤ y := hb.2.1.trans (min_le_left _ _)
    have m := ma u ⟨hu,le_min ux (ub.trans (hb.2.1.trans (min_le_right _ _))),trivial⟩
    apply le_trans _ (add_le_add_right m _)
    unfold offer
    rw [← min_add_add_right]
    have shift : b-u ≤ y-x := by
      dsimp only [u]
      rcases le_total b x with e|e
      · rw [min_eq_left e];linarith
      · rw [min_eq_right e];linarith
    apply min_le_min
    · have e := div_le_self (sub_nonneg.mpr ub) (dem k)
      rw [sub_div] at e
      linarith
    · linarith [(h (x-u) (y-b) (sub_nonneg.mpr ux) (by linarith)).2]

def value (d : Input n) (rule : AllocationRule) (m : ℕ) := continuation rule d (m+1)
theorem start (q : ℝ) : value d rule 0 q = series (fun k => d.mass k * terminal k q) := by
  unfold value
  rw [continuation]
  simp only [demand,terminal,Nat.cast_add,Nat.cast_one]
theorem step (m : ℕ) (q : ℝ) : value d rule (m+1) q =
    series (fun k => d.mass k * optimum rule (value d rule m) k q) := by
  unfold value
  rw [continuation]
  simp only [optimum,offer,demand,Nat.cast_add,Nat.cast_one]
theorem regular (hd : accepts d) (m : ℕ) :
    (∀ q, 0 ≤ q → Prob (value d rule m q)) ∧ (rule = .divisible → Good (value d rule m)) := by
  induction m with
  | zero =>
    have eq : value d rule 0 = fun q => series (fun k => d.mass k * terminal k q) :=
      funext (start d rule)
    rw [eq]
    exact ⟨fun q h => (expect d hd _ (fun k => terminalProb k _ h)).1,
      fun _ => expectGood d hd _ terminalProb terminalGood⟩
  | succ m ih =>
    have eq : value d rule (m+1) =
        fun q => series (fun k => d.mass k * optimum rule (value d rule m) k q) :=
      funext (step d rule m)
    rw [eq]
    have a := valueProb rule (value d rule m) ih.2 ih.1
    refine ⟨fun q h => (expect d hd _ (fun k => a k _ h)).1,?_⟩
    intro h
    apply expectGood d hd _ a
    subst rule
    exact valueGood _ (ih.2 rfl)
theorem baseSum (hd : accepts d) (q : ℝ) (hq : 0 ≤ q) :
    (∑' k, d.mass k * min q (demand k) / demand k) = value d rule 0 q := by
  rw [start]
  simp only [mul_div_assoc]
  exact (expect d hd _ (fun k => terminalProb k q hq)).2.tsum_eq
theorem stepSum (hd : accepts d) (m : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    (∑' k, d.mass k * optimum rule (value d rule m) k q) = value d rule (m+1) q := by
  rw [step]
  obtain ⟨a,b⟩ := regular d rule hd m
  exact (expect d hd _ (fun k => valueProb rule _ b a k q hq)).2.tsum_eq
def leg (r : Route n) (i : Fin r.length) :=
  (if i.val+1 = r.length then d.cost (some (r.get i)) none else 0) +
  ∑ j : Fin r.length, if j.val = i.val+1 then d.cost (some (r.get i)) (some (r.get j)) else 0
theorem consSum (j : Fin n) (r : Route n) (f : Fin (j::r).length → ℝ) :
    (∑ i, f i) = f (0 : Fin (r.length+1)) + (∑ i : Fin r.length, f i.succ) :=
  Fin.sum_univ_succ f
theorem follow (j : Fin n) (r : Route n) (i : Fin r.length) :
    leg d (j::r) i.succ = leg d r i := by
  unfold leg
  rw [consSum]
  simp [Fin.val_succ]
theorem head (j : Fin n) (r : Route n) :
    leg d (j::r) (0 : Fin (r.length+1)) = d.cost (some j) (r.head?.map some |>.getD none) := by
  cases r with
  | nil => simp [leg]
  | cons k r =>
    unfold leg
    rw [consSum, consSum]
    simp [Fin.val_succ]
theorem path (prev : Node n) (r : Route n) :
    travel d prev r = d.cost prev (r.head?.map some |>.getD none) + ∑ i,leg d r i := by
  induction r generalizing prev with
  | nil => simp [travel]
  | cons j r ih =>
    rw [travel,ih,consSum,head]
    simp only [follow]
    rfl
theorem total (r : Route n) (hr : r ≠ []) :
    (∑ i : Fin r.length, (((if i.val=0 then d.cost none (some (r.get i)) else 0) +
     (if i.val+1 = r.length then d.cost (some (r.get i)) none else 0)) +
       ∑ j : Fin r.length, if j.val = i.val+1 then d.cost (some (r.get i)) (some (r.get j)) else 0))
      = travel d none r := by
  rw [path]
  simp only [add_assoc, Finset.sum_add_distrib]
  cases r with
  | nil => contradiction
  | cons j r =>
    rw [consSum]
    simp [leg,Finset.sum_add_distrib]
abbrev Tail (n : ℕ) := Route n → ℕ → ℝ → ℝ
abbrev Local (n : ℕ) := Route n → ℕ → ℝ → ℕ → ℝ
abbrev Perm (r : Route n) := r.length > 0 ∧ r.Nodup
abbrev Next (r : Route n) (i : ℕ) (q : ℝ) := Perm r ∧ i+1 < r.length ∧ 0 ≤ q
abbrev Base (v : Tail n) := ∀ r i q, Perm r ∧ i+1=r.length ∧ 0 ≤ q →
    v r i q = ∑' k,d.mass k * min q (demand k) / demand k
abbrev Opt (d : Input n) (rule : AllocationRule) (v : Tail n) (f : Local n) := ∀ r i q k,
    Perm r ∧ (i+1 < r.length ∧ 0 ≤ q) ∧ 0 < d.mass k →
    MaxAt rule (v r (i+1)) k q (f r i q k)
abbrev Rec (v : Tail n) (f : Local n) := ∀ r i q, Next r i q →
    v r i q = (∑' k,d.mass k * f r i q k) ∧
    ∃ b : ℝ, ∀ m : ℕ, (∑ k : Fin m,d.mass k.val * |f r i q k.val|) ≤ b
abbrev Raw (n : ℕ) := Plan n × Tail n × Local n
def decoded (a : AllocationRule) (n : ℕ) : ModelJudge.Model (Input n) (Plan n) ℝ where
  Raw := fun _ => Raw n
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ r : Route n, Perm r → 0 ≤ d.capacity) ∧
    (∀ (r : Route n) i q k, (Perm r ∧ (i+1 < r.length ∧ 0 ≤ q) ∧ 0 < d.mass k) →
      ∀ b, allowed a q (demand k) b → b ≤ min q (demand k) ∧ 0 ≤ q-b) ∧
    Base d x.2.1 ∧ Opt d a x.2.1 x.2.2 ∧ Rec d x.2.1 x.2.2 ∧
    (∀ r ∈ x.1, Perm r ∧ d.target ≤ x.2.1 r 0 d.capacity) ∧
    ∀ j : Fin n, (∑ r in x.1,if j ∈ r then (1:ℝ) else 0) = 1
  observe := fun _ x => x.1
  value := (submitted n).value
  sense := .min
theorem decode (n : ℕ) (d : Input n) (x : Raw n) :
    (decoded .divisible n).feasible d x ↔ (submitted n).feasible d x := by
  simp only [decoded,Opt,Base,Rec,MaxAt,offer,allowed,demand,submitted,and_true]
theorem localEq (v f : ℝ → ℝ) (q : ℝ) (k : ℕ) (b : ℝ)
    (h : ∀ y, 0 ≤ y → v y = f y) (hm : MaxAt rule v k q b) :
    b = optimum rule f k q := by
  have o (x : ℝ) (hx : allowed rule q (demand k) x) : offer v k q x = offer f k q x := by
    unfold offer
    rw [h _ (sub_nonneg.mpr (hx.2.1.trans (min_le_left _ _)))]
  obtain ⟨⟨x,hx,e⟩,g⟩ := hm
  exact (maxEq f k q b (rule:=rule) ⟨⟨x,hx,e.trans (o x hx)⟩,
    fun y hy => (o y hy).symm.trans_le (g y hy)⟩).symm
theorem unroll (hd : accepts d) (v : Tail n) (f : Local n)
    (b : Base d v) (a : Opt d rule v f) (g : Rec d v f) (r : Route n) (hr : Perm r)
    (m i : ℕ) (e : i+m+1=r.length) (q : ℝ) (hq : 0 ≤ q) :
    v r i q = value d rule m q := by
  induction m generalizing i q with
  | zero => exact (b r i q ⟨hr,e,hq⟩).trans (baseSum d rule hd q hq)
  | succ m ih =>
    have l : i+1 < r.length := by omega
    rw [(g r i q ⟨hr,l,hq⟩).1,←stepSum d rule hd m q hq]
    apply tsum_congr
    intro k
    rcases (hd.2.2.2.2.1 k).eq_or_lt with z|z
    · rw [←z,zero_mul,zero_mul]
    · rw [localEq rule (v r (i+1)) (value d rule m) q k _ (ih _ (by omega)) (a r i q k ⟨hr,⟨l,hq⟩,z⟩)]
def witness (d : Input n) (rule : AllocationRule) (y : Plan n) : Raw n :=
  (y,fun r i => value d rule (r.length-i-1),
    fun r i q k => optimum rule (value d rule (r.length-(i+1)-1)) k q)
theorem count (y : Plan n) (j : Fin n) :
    (∑ r in y, if j ∈ r then (1:ℝ) else 0) = 1 ↔ (y.filter (fun r => j ∈ r)).card = 1 := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_eq_one]
theorem initial (r : Route n) (hr : Perm r) :
    value d rule (r.length-0-1) d.capacity = continuation rule d r.length d.capacity := by
  unfold value
  have h := hr.1
  rw [show r.length-0-1+1 = r.length by omega]
theorem forward (hd : accepts d) (y : Plan n) (hy : (model rule n).feasible d y) :
    (decoded rule n).feasible d (witness d rule y) := by
  refine ⟨fun _ _ => hd.2.1,fun _ _ _ _ _ _ h => ⟨h.2.1,
    sub_nonneg.mpr (h.2.1.trans (min_le_left _ _))⟩,?_,?_,?_,?_,fun j => (count y j).2 (hy.2 j)⟩
  · rintro r i q ⟨_,e,h⟩
    simp only [witness,show r.length-i-1 = 0 by omega]
    exact (baseSum d rule hd q h).symm
  · rintro r i q k ⟨_,⟨_,h⟩,_⟩
    exact attain rule _ (regular d rule hd _).2 k q h
  · rintro r i q ⟨_,l,h⟩
    let m := r.length-(i+1)-1
    have em : r.length-i-1=m+1 := by omega
    obtain ⟨a,b⟩ := regular d rule hd m
    simp only [witness,em]
    refine ⟨(stepSum d rule hd m q h).symm,1,fun u => ?_⟩
    apply le_trans _ (hd.2.2.2.2.2.1 u)
    apply Finset.sum_le_sum
    intro k _
    have e := valueProb rule _ b a k.val q h
    exact mul_le_of_le_one_right (hd.2.2.2.2.1 _) (by rw [abs_of_nonneg e.1];exact e.2)
  · intro r hr
    obtain ⟨he,hn,z⟩ := hy.1 r hr
    have hp : Perm r := ⟨List.length_pos.mpr he,hn⟩
    exact ⟨hp,z.trans_eq (initial d rule r hp).symm⟩
theorem back (hd : accepts d) (x : Raw n) (hx : (decoded rule n).feasible d x) :
    (model rule n).feasible d x.1 := by
  obtain ⟨_,_,b,a,g,w,k⟩ := hx
  refine ⟨?_,fun j => (count _ _).1 (k j)⟩
  intro r hr
  obtain ⟨hp,hp'⟩ := w r hr
  have e := hp.1
  have f := unroll d rule hd x.2.1 x.2.2 b a g r hp (r.length-0-1) 0 (by omega) d.capacity hd.2.1
  exact ⟨List.length_pos.mp e,hp.2,hp'.trans_eq (f.trans (initial d rule r hp))⟩
theorem routeCost (x : Raw n) (hx : (model rule n).feasible d x.1) :
    (decoded rule n).value d x = (model rule n).value d x.1 :=
  Finset.sum_congr rfl (fun r hr => total d r (hx.1 r hr).1)
theorem allRules (rule : AllocationRule) (n : ℕ) :
    PlanGraph.Equivalent (model rule n) (decoded rule n) := by
  apply PlanGraph.equivalentOfTransfers (a:=model rule n) (b:=decoded rule n) rfl
  · exact fun d hd y hy => ⟨_,forward d rule hd y hy,rfl,routeCost d rule _ hy⟩
  · intro d hd x h
    have e := back d rule hd x h
    exact ⟨x.1,e,rfl,(routeCost d rule x e).symm⟩
end Routes
open Routes
theorem effective (n : ℕ) : PlanGraph.Equivalent (gold n) (submitted n) := by
  apply PlanGraph.equivalentOfTransfers (a:=gold n) (b:=submitted n) rfl
  · intro d hd y hy
    let x := witness d .divisible y
    exact ⟨x,(decode n d x).mp (forward d .divisible hd y hy),rfl,routeCost d .divisible x hy⟩
  · intro d hd x h
    have e := back d .divisible hd x ((decode n d x).mpr h)
    exact ⟨x.1,e,rfl,(routeCost d .divisible x e).symm⟩
end
#print axioms Routes.total
#print axioms Routes.regular
#print axioms Routes.attain
#print axioms Routes.unroll
#print axioms Routes.allRules
#print axioms effective

#check effective

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent ((AllocationVariants.model .divisible) p) (submitted p) := effective
#print axioms R13exact
#check R13exact
#check Routes.total
#check Routes.regular
#check Routes.attain
#check Routes.unroll
#check Routes.allRules
#check effective
