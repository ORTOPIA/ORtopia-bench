import Submission
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Constructions.Prod.Integral
namespace Retail41
noncomputable section
open UniformStock MeasureTheory Set
open scoped ENNReal
open Classical
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4500000
set_option maxRecDepth 7200
set_option autoImplicit false
set_option linter.unusedVariables false

def d : UniformStock.Input := ⟨.repeating,100,-4,6,1,1,1,1/2,3/2,1⟩
def test : Cycle := ⟨5,6,fun x => if x < -3 then 0 else 1⟩
def box := Icc (-1:ℝ) 1
def law := volume.restrict box
def hit (x p : ℝ) := x - (6+1*(1-p))
def penalty (z : ℝ) := if |z| ≤ 1 then (1*1 + z*z)/(2*1) else |z|
def gain (x p : ℝ) := (p-1/2)*(6+1*(1-p))-3/2-1*penalty (hit x p)
def av (f : ℝ → ℝ) := (∫ e, f e ∂law)/2
lemma avgEq (f : ℝ → ℝ) : avg d f = av f := by simp [avg,d,av,law,box]
lemma indicator (f : ℝ → ℝ) :
    (∫ e : ℝ, if -1 ≤ e ∧ e ≤ 1 then f e else 0)/(2*1) = av f := by
  unfold av law box
  rw [← integral_indicator measurableSet_Icc]
  simp [Set.indicator,mem_Icc]
lemma mass (u : ℝ) : (∫ _ : ℝ, u ∂law) = 2*u := by
  simp [law,box,setIntegral_const,Real.volume_Icc,smul_eq_mul];norm_num
lemma ci (u : ℝ) : Integrable (fun _ : ℝ => u) law :=
  integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
lemma bound {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ e ∈ box, f e ≤ b) : av f ≤ b := by
  by_cases hi : Integrable f law
  · have a := setIntegral_mono_on hi (ci b) measurableSet_Icc h
    change (∫ e, f e ∂law) ≤ ∫ _ : ℝ,b ∂law at a
    rw [mass] at a
    unfold av
    linarith
  · simp [av,integral_undef hi,hb]
theorem gainBounds {p : ℝ} (hp : p ≤ 1) (x : ℝ) :
    gain x p ≤ 1 ∧ (1 ≤ gain x p → p = 1 ∧ x = 6) ∧
    (x ≤ 4 → gain x p ≤ -1/2) ∧ (9 < x → 0 ≤ p → gain x p < 0) := by
  have lo : 1/2 ≤ penalty (hit x p) := by
    unfold penalty
    split
    · rw [mul_one (2:ℝ)]; nlinarith [sq_nonneg (hit x p)]
    · linarith
  have g : (p-1/2)*(6+1*(1-p)) ≤ 3 := by nlinarith [sq_nonneg (1-p)]
  unfold gain
  refine ⟨by linarith,?_,?_,?_⟩
  · intro h
    have a : p = 1 := by nlinarith [sq_nonneg (1-p)]
    have b : penalty (hit x p) ≤ 1/2 := by linarith
    refine ⟨a,?_⟩
    unfold penalty hit at b
    split at b
    · rw [mul_one (2:ℝ),a] at b; nlinarith [sq_nonneg (x - 6)]
    · linarith
  · intro hx
    have h : 2 ≤ |hit x p| := by unfold hit; linarith [neg_le_abs (x-(6+1*(1-p)))]
    rw [penalty,if_neg (by linarith : ¬|hit x p| ≤ 1)]
    linarith
  · intro hx hlo
    have h : 2 < |hit x p| := by unfold hit; linarith [le_abs_self (x-(6+1*(1-p)))]
    rw [penalty,if_neg (by linarith : ¬|hit x p| ≤ 1)]
    linarith

abbrev X := (submitted ()).Raw d
def cycle (x : X) := x.2.2.1
def M (x : X) := x.2.2.2.2.2.1
def I (x : X) := x.2.2.2.2.2.2.1
def visit (x : X) := x.2.2.2.1
def score (x : X) := x.2.2.2.2.1
def size (x : X) (y : ℝ) := hit y ((cycle x).price y)
theorem rows {x : X} (hx : (submitted ()).feasible d x) :
    x.1 = Plan.fixedCycle (cycle x) ∧ (cycle x).threshold ≤ (cycle x).level ∧
    (∀ y, 0 ≤ (cycle x).price y ∧ (cycle x).price y ≤ 1) ∧
    Measurable (cycle x).price ∧
    ∀ y : ℝ, (y < (cycle x).threshold → I x y = 0) ∧
    ((cycle x).threshold ≤ y → 1 ≤ M x y ∧
      I x y = gain y ((cycle x).price y) + av (fun e => I x (size x y - e))) := by
  obtain ⟨_,_,_,cs,recurs,_⟩ := hx
  change (if d.task = Task.repeating then _ else _) at cs
  rw [if_pos (show d.task = Task.repeating from rfl)] at cs
  refine ⟨cs.1,cs.2.1,cs.2.2.1,cs.2.2.2,?_⟩
  intro y
  have a := recurs y rfl
  constructor
  · intro h
    change y < x.2.2.1.threshold at h
    rw [if_pos h] at a
    exact a.2
  · intro h
    change x.2.2.1.threshold ≤ y at h
    rw [if_neg (not_lt.mpr h)] at a
    refine ⟨a.1,?_⟩
    rw [← indicator]
    exact a.2.2

theorem limits {x : X} (hx : (submitted ()).feasible d x) (n : ℕ) :
    ∀ y, y < (cycle x).threshold + 5*n →
      I x y ≤ 1 ∧ (y ≤ 4 → I x y ≤ 0) ∧
        (1 ≤ I x y → (cycle x).price y = 1 ∧ y = 6) := by
  obtain ⟨_,_,hp,_,recurs⟩ := rows hx
  induction n with
  | zero =>
    intro y hy
    rw [(recurs y).1 (by simpa using hy)]
    norm_num
  | succ n ih =>
    intro y hy
    by_cases yl : y < (cycle x).threshold
    · rw [(recurs y).1 yl]
      norm_num
    rw [((recurs y).2 (le_of_not_gt yl)).2]
    have step (e : ℝ) (he : e ∈ box) : size x y - e ≤ y - 5 := by
      change -1 ≤ e ∧ e ≤ 1 at he
      unfold size hit
      linarith [(hp y).2]
    have next (e : ℝ) (he : e ∈ box) := ih (size x y - e)
      (by push_cast at hy;linarith [step e he])
    obtain ⟨b,j,l,r⟩ := gainBounds (hp y).2 y
    by_cases cut : y ≤ 9
    · have hv := bound (f:=fun e => I x (size x y-e)) le_rfl (fun e he =>
        (next e he).2.1 (by linarith [step e he]))
      refine ⟨by linarith,fun hh => by linarith [l hh],fun h => j (by linarith)⟩
    · have hv := bound (f:=fun e => I x (size x y-e)) zero_le_one (fun e he => (next e he).1)
      have a := r (by linarith) (hp y).1
      exact ⟨by linarith,by intro h;linarith,by intro h;exfalso;linarith⟩

theorem price {x : X} (hx : (submitted ()).feasible d x) (h : 0 ≤ ((submitted ()).value d x).1) :
    (cycle x).price (cycle x).level = 1 ∧ (cycle x).level = 6 ∧ 1 ≤ I x 6 := by
  obtain ⟨_,hs,_,_,recurs⟩ := rows hx
  have hM := ((recurs _).2 hs).1
  change 0 ≤ (I x (cycle x).level - 1) / M x (cycle x).level at h
  have hi : 1 ≤ I x (cycle x).level := by
    have g := (le_div_iff (show 0 < M x (cycle x).level by linarith)).mp h
    linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((cycle x).level - (cycle x).threshold)
  obtain ⟨p,l⟩ := (limits hx n (cycle x).level (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])).2.2 hi
  exact ⟨p,l,by rwa [l] at hi⟩

lemma boundedInt {f : ℝ → ℝ} (h : Continuous f) : Integrable f law :=
  h.continuousOn.integrableOn_Icc
lemma avE : (∫ e : ℝ, e ∂law) = 0 := by
  unfold law box
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),integral_id]
  norm_num
lemma avAbs : (∫ e : ℝ, |e| ∂law) = 1 := by
  unfold law box
  have g : Continuous (fun e : ℝ => |e|) := continuous_id.abs
  have l : (∫ e : ℝ in (-1)..0, |e|) = -(∫ e : ℝ in (-1)..0, e) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro e he
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at he
    exact abs_of_nonpos he.2
  have r : (∫ e : ℝ in (0)..1, |e|) = ∫ e : ℝ in (0)..1, e := by
    apply intervalIntegral.integral_congr
    intro e he
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at he
    exact abs_of_nonneg he.1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (g.intervalIntegrable (-1) 0) (g.intervalIntegrable 0 1),
      l,r,integral_id,integral_id]
  norm_num
lemma intE : Integrable (fun e : ℝ => e) law := boundedInt continuous_id
lemma intAbs : Integrable (fun e : ℝ => |e|) law := intE.abs
lemma averaged (a b c : ℝ) : av (fun e => a+b*e-c*|e|) = a - c/2 := by
  unfold av
  have hint : Integrable (fun e => a+b*e) law := (ci a).add (intE.const_mul b)
  rw [integral_sub hint (intAbs.const_mul c),
    integral_add (ci a) (intE.const_mul b),mass,integral_mul_left,integral_mul_left,avE,avAbs]
  ring

def step (v : ℝ) (e : ℝ) (n : ℕ) := 6+e-(1/2)*(6-v)-1-(3/2+|e|) + if n = 0 then 0 else -e/2
lemma avStep (v : ℝ) (n : ℕ) : av (fun e => step v e n) = v/2 := by
  have he : (fun e => step v e n) = fun e => v/2+1/2+(if n=0 then 1 else 1/2)*e-1*|e| := by
    funext e
    unfold step
    split <;> ring
  rw [he,averaged]
  ring

lemma middle (n : ℕ) (h : List Record) (v : ℝ) (hv : v ∈ Icc (-2:ℝ) 1) :
    implementable d (stationary test) n h v ∧
    expected d (stationary test) n h v = if n=0 then 0 else v/2 := by
  induction n generalizing h v with
  | zero => simp [expected,implementable]
  | succ n ih =>
    have low : -2 ≤ v := hv.1
    have high : v ≤ 1 := hv.2
    have act : stationary test h v = ⟨6,1⟩ := by
      simp [stationary,test,show v < 5 by linarith,not_lt.mpr (show -3 ≤ v by linarith)]
    let u : Order := ⟨6,1⟩
    let f := fun e => profit d v u (mean d u.price+e) +
      expected d (stationary test) n (h++[⟨u,mean d u.price+e⟩]) (u.target-(mean d u.price+e))
    have next (e : ℝ) (he : e ∈ box) :
        implementable d (stationary test) n (h++[⟨u,mean d u.price+e⟩]) (u.target-(mean d u.price+e)) ∧
        f e = step v e n := by
      have a : u.target-(mean d u.price+e) = -e := by simp [u,d,mean]
      have r : u.target-(mean d u.price+e) ∈ Icc (-2:ℝ) 1 := by
        rw [a]; change -1 ≤ e ∧ e ≤ 1 at he;constructor <;> linarith
      refine ⟨(ih _ _ r).1,?_⟩
      dsimp only [f]
      rw [(ih _ _ r).2,a]
      simp [profit,d,mean,u,realCost,step,show v < 6 by linarith]
    have eq : f =ᵐ[law] (fun e => step v e n) :=
      (ae_restrict_mem measurableSet_Icc).mono fun e he => (next e he).2
    constructor
    · rw [implementable,act]
      refine ⟨by dsimp;linarith,zero_le_one,le_rfl,?_,fun e he => (next e he).1⟩
      exact (boundedInt (show Continuous (fun e => step v e n) by unfold step;split <;> continuity)).congr eq.symm
    · rw [expected,act,avgEq, if_neg (Nat.succ_ne_zero _)]
      change av f = _
      exact (congrArg (· / 2) (integral_congr_ae eq)).trans (avStep v n)

def reference : Plan := .fixedCycle test
theorem finite :
    (WholeReference.model ()).feasible d reference ∧
    ((WholeReference.model ()).value d reference).2 = -9 / 100 := by
  have basic (n : ℕ) (hn : 0<n) :
      implementable d (stationary test) (n+1) [] (-4) ∧
      expected d (stationary test) (n+1) [] (-4) = -9 := by
    let u : Order := ⟨6,0⟩
    have act : stationary test [] (-4) = u := by norm_num [stationary,test,u]
    let f := fun e => profit d (-4) u (mean d u.price+e) +
      expected d (stationary test) n [⟨u,mean d u.price+e⟩] (u.target-(mean d u.price+e))
    have next (e : ℝ) (he : e ∈ box) :
        implementable d (stationary test) n [⟨u,mean d u.price+e⟩] (u.target-(mean d u.price+e)) ∧
        f e = -9+(-3/2)*e-0*|e| := by
      change -1 ≤ e ∧ e ≤ 1 at he
      have a : u.target-(mean d u.price+e) = -1-e := by simp [u,d,mean];ring
      have r : u.target-(mean d u.price+e) ∈ Icc (-2:ℝ) 1 := by rw [a];constructor <;> linarith
      refine ⟨(middle n _ _ r).1,?_⟩
      dsimp only [f]
      rw [(middle n _ _ r).2,if_neg hn.ne',a]
      unfold profit realCost
      rw [a,abs_of_nonpos (by linarith : -1-e ≤ 0)]
      norm_num [u,d,mean]
      ring
    have eq : f =ᵐ[law] (fun e => -9+(-3/2)*e-0*|e|) :=
      (ae_restrict_mem measurableSet_Icc).mono fun e he => (next e he).2
    constructor
    · rw [implementable,act]
      refine ⟨by norm_num [u],le_rfl,zero_le_one,?_,fun e he => (next e he).1⟩
      exact (boundedInt (show Continuous (fun e : ℝ => -9+(-3/2)*e-0*|e|) by continuity)).congr eq.symm
    · rw [expected,act,avgEq]
      change av f = _
      refine (congrArg (· / 2) (integral_congr_ae eq)).trans ?_
      rw [← show ∀ g, av g = (∫ e,g e ∂law)/2 from fun _ => rfl, averaged]
      ring
  obtain ⟨impl,h⟩ := basic 99 (by decide)
  constructor
  · refine ⟨by norm_num [test],?_,?_,impl⟩
    · exact Measurable.ite measurableSet_Iio measurable_const measurable_const
    · intro x; unfold test;dsimp;split <;> norm_num
  · change expected d (stationary test) 100 [] (-4) / (↑(100:ℕ):ℝ) = _
    rw [h];norm_num
theorem rate0 : ((WholeReference.model ()).value d reference).1 = 0 := by
  have a : lengthBound d test = 2 := by
    unfold lengthBound
    norm_num [test,d]
    have hh : ⌈(1:ℝ) / 5⌉₊ = 1 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
    norm_num [hh]
  have eq (count : Bool) : cycleSum d test count 2 test.level = 1 := by
    rw [cycleSum,if_neg (by norm_num [test]),avgEq]
    have step : ∀ e ∈ box, cycleSum d test count 1 (test.level-mean d (test.price test.level)-e)=0 := by
      intro e he
      change -1 ≤ e ∧ e ≤ 1 at he
      rw [cycleSum, if_pos (by norm_num [test,d,mean];linarith)]
    cases count
    · change av _ = _
      trans av (fun e => 3/2+0*e-1*|e|)
      · apply congrArg (· / 2)
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with e he
        dsimp only
        rw [step e he]
        norm_num [d,test,mean,realCost]
        ring
      · rw [averaged]; norm_num
    · trans av (fun _ => 1)
      · apply congrArg (· / 2)
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with e he
        dsimp only
        rw [step e he]
        simp
      · rw [av,mass];norm_num
  change rate d test = _
  rw [rate,a,eq,eq];norm_num [d]


lemma valueWhen {x : X} (hx : (submitted ()).feasible d x)
    (hs : 1 ≤ (cycle x).threshold)
    (hy : (cycle x).level = 6)
    (hp : (cycle x).price 6 = 1) :
    ((submitted ()).value d x).2 = -2/100 := by
  have hi : x.2.2.1.level = 6 := hy
  have hp' : x.2.2.1.price 6 = 1 := hp
  have aux (n : ℕ) (h : List Record) (v : ℝ) (hv : v < 1)
      (hh : visit x n h v) :
      score x n h v = if n=0 then 0 else v/2 := by
    induction n generalizing v h with
    | zero => simpa only [if_pos rfl] using hx.2.2.1 0 h v hh
    | succ n ih =>
      have a := hx.2.2.1 (n+1) h v hh
      have b := hx.2.1.2 (n+1) h v
      have ht : v < x.2.2.1.threshold := lt_of_lt_of_le hv hs
      simp only [if_pos (show d.task = Task.repeating from rfl), if_pos ht, hi, hp'] at a b
      rw [if_false] at a
      rw [if_neg (Nat.succ_ne_zero _)]
      let u : Order := ⟨6,1⟩
      let f := fun e => profit d v u (mean d u.price+e) +
        score x n (h++[Record.mk u (mean d u.price+e)]) (u.target-(mean d u.price+e))
      have eq : score x (n+1) h v = av f := by rw [← indicator];exact a
      rw [eq, ← avStep v n]
      unfold av law box
      rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
      apply congrArg (· / 2)
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with e he
      have h' : visit x n (h++[Record.mk u (mean d u.price+e)]) (u.target-(mean d u.price+e)) :=
        b e ⟨⟨hh,Nat.succ_pos _⟩,he.1.le,he.2⟩
      have s : u.target-(mean d u.price+e) = -e := by simp [u,d,mean]
      have v' : u.target-(mean d u.price+e) < 1 := by rw [s];linarith [he.1]
      dsimp only [f]
      rw [ih _ _ v' h',s]
      simp [profit,d,mean,u,realCost,step,show v < 6 by linarith]
  have result := aux 100 [] (-4) (by norm_num) hx.2.1.1
  change score x 100 [] (-4) / (↑(100:ℕ):ℝ) = _
  rw [result];norm_num


lemma avMono {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (ig : Integrable g law)
    (h : ∀ e ∈ box, f e ≤ g e) (hg : av g ≤ b) : av f ≤ b := by
  by_cases hi : Integrable f law
  · exact le_trans (div_le_div_of_nonneg_right
      (setIntegral_mono_on hi ig measurableSet_Icc h) (by norm_num : (0:ℝ) ≤ 2)) hg
  · simp [av,integral_undef hi,hb]

lemma avUpper (z : ℝ) : av (fun e => 3/2 - |z-e|) ≤ 1 := by
  have a : Integrable (fun e : ℝ => |z-e|) law := boundedInt (by continuity)
  have b : Integrable (fun e : ℝ => |z- -e|) law := boundedInt (by continuity)
  have hb : (∫ e : ℝ, |z- -e| ∂law) = ∫ e : ℝ, |z-e| ∂law := by
    unfold law box
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
        ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    simpa only [neg_neg] using intervalIntegral.integral_comp_neg
      (a:=(-1:ℝ)) (b:=1) (fun e : ℝ => |z-e|)
  have c : (∫ e : ℝ, |e| + |e| ∂law) ≤ ∫ e : ℝ, |z-e| + |z- -e| ∂law := by
    apply integral_mono (intAbs.add intAbs) (a.add b)
    intro e
    change |e|+|e| ≤ |z-e|+|z- -e|
    rcases le_total e 0 with h|h
    · rw [abs_of_nonpos h];linarith [le_abs_self (z-e),neg_le_abs (z- -e)]
    · rw [abs_of_nonneg h];linarith [neg_le_abs (z-e),le_abs_self (z- -e)]
  rw [integral_add intAbs intAbs, integral_add a b,hb,avAbs] at c
  rw [av,integral_sub (ci (3/2)) a,mass]
  linarith

lemma cycleMax (s : Cycle) (hp : ∀ y, 0 ≤ s.price y ∧ s.price y ≤ 1)
    (n : ℕ) (v : ℝ) :
    0 ≤ cycleSum d s true n v ∧ cycleSum d s false n v ≤ 1 ∧
    (v ≤ 4 → cycleSum d s false n v ≤ 0) := by
  induction n generalizing v with
  | zero => simp [cycleSum]
  | succ n ih =>
    rw [cycleSum,cycleSum]
    by_cases hl : v < s.threshold
    · simp [hl]
    simp only [if_neg hl,avgEq, if_pos rfl, Bool.false_eq_true, if_false]
    let z := v - mean d (s.price v)
    have p := hp v
    have zd : z = v - (6+1*(1-s.price v)) := rfl
    have q : (s.price v-1/2)*mean d (s.price v) ≤ 3 := by
      simp only [d,mean];nlinarith [sq_nonneg (1-s.price v)]
    constructor
    · apply div_nonneg _ (by norm_num : (0:ℝ) ≤ 2)
      exact integral_nonneg (fun e => add_nonneg zero_le_one (ih _).1)
    let f := fun e => (s.price v-1/2)*mean d (s.price v) - (3/2+1*|z-e|) + cycleSum d s false n (z-e)
    change av f ≤ 1 ∧ (v ≤ 4 → av f ≤ 0)
    by_cases low : v ≤ 4
    · have h : av f ≤ 0 := by
        apply avMono (g:=fun e => -1/2+(-1)*e-0*|e|) le_rfl (boundedInt (by continuity))
        · intro e he
          change -1 ≤ e ∧ e ≤ 1 at he
          dsimp only [f]
          linarith [neg_le_abs (z-e), (ih (z-e)).2.2 (by linarith)]
        · rw [averaged];norm_num
      exact ⟨h.trans zero_le_one,fun _ => h⟩
    refine ⟨?_,fun h => (low h).elim⟩
    by_cases mid : v ≤ 9
    · refine avMono zero_le_one (boundedInt (by continuity)) ?_ (avUpper z)
      intro e he
      change -1 ≤ e ∧ e ≤ 1 at he
      dsimp only [f];linarith [(ih (z-e)).2.2 (by linarith)]
    · apply avMono (g:=fun e => 1/2+1*e-0*|e|) zero_le_one (boundedInt (by continuity))
      · intro e he
        dsimp only [f];linarith [(ih (z-e)).2.1,le_abs_self (z-e)]
      · rw [averaged];norm_num

theorem optimal (r : Plan) (h : (WholeReference.model ()).feasible d r) :
    ((WholeReference.model ()).value d r).1 ≤ 0 := by
  cases r with
  | adaptive _ => exact False.elim h
  | fixedCycle s =>
    have a := cycleMax s h.2.2.1 (lengthBound d s) s.level
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a.2.1) a.1


theorem extensionI {x : X} (hx : (submitted ()).feasible d x) (n : ℕ) :
    ∃ (g : ℝ → ℝ) (C : ℝ), Measurable g ∧ 0 ≤ C ∧ ∀ y,
      y ≤ 1 → y < (cycle x).threshold + 5*n →
      g y = I x y ∧ -C ≤ I x y ∧ I x y ≤ 0 ∧
      ((cycle x).threshold ≤ y → I x y < 0) := by
  obtain ⟨_,_,hp,hm,hr⟩ := rows hx
  induction n with
  | zero =>
    refine ⟨fun _ => 0,0,measurable_const,le_rfl,?_⟩
    intro y hy hy'
    have hl : y < (cycle x).threshold := by simpa using hy'
    rw [(hr y).1 hl]
    exact ⟨rfl,by norm_num,le_rfl,fun h => (not_lt.mpr h hl).elim⟩
  | succ n ih =>
    obtain ⟨g,C,hg,hC,ih⟩ := ih
    have hz : Measurable (size x) :=
      measurable_id.sub (measurable_const.add (measurable_const.mul (measurable_const.sub hm)))
    let w := fun y => ((cycle x).price y-1/2)*(6+1*(1-(cycle x).price y))-3/2 + size x y
    have hw : Measurable w := (((hm.sub measurable_const).mul
      (measurable_const.add (measurable_const.mul (measurable_const.sub hm)))).sub measurable_const).add hz
    have hi : Measurable (fun y => av (fun e => g (size x y-e))) := by
      have h : Measurable (Function.uncurry (fun (y e : ℝ) => g (size x y - e))) :=
        hg.comp ((hz.comp measurable_fst).sub measurable_snd)
      letI : SigmaFinite law := by unfold law;infer_instance
      exact (StronglyMeasurable.integral_prod_right (ν:=law)
        h.stronglyMeasurable).measurable.div_const 2
    refine ⟨fun y => if y < (cycle x).threshold then 0 else w y + av (fun e => g (size x y-e)),
      C+12+|(cycle x).threshold|,Measurable.ite measurableSet_Iio measurable_const (hw.add hi),
      by positivity,?_⟩
    intro y hy hy'
    dsimp only
    by_cases hl : y < (cycle x).threshold
    · rw [if_pos hl,(hr y).1 hl]
      exact ⟨rfl,by linarith [abs_nonneg (cycle x).threshold],le_rfl,fun h => (not_lt.mpr h hl).elim⟩
    have p := hp y
    have hz' : size x y ≤ y - 6 := by unfold size hit;linarith
    have next (e : ℝ) (he : e ∈ box) := ih (size x y - e)
      (by change -1 ≤ e ∧ e ≤ 1 at he;linarith)
      (by change -1 ≤ e ∧ e ≤ 1 at he;push_cast at hy';linarith)
    have eq : av (fun e => g (size x y-e)) = av (fun e => I x (size x y-e)) := by
      apply congrArg (· / 2)
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with e he using (next e he).1
    have hupper := bound (f:=fun e => I x (size x y-e)) le_rfl (fun e he => (next e he).2.2.1)
    have hlower := bound (f:=fun e => -I x (size x y-e)) hC (fun e he => neg_le.mpr (next e he).2.1)
    rw [av,integral_neg] at hlower
    have hw' : gain y ((cycle x).price y) = w y := by
      dsimp only [gain,w]
      change ((cycle x).price y-1/2)*(6+1*(1-(cycle x).price y))-3/2-1*penalty (size x y) = _
      rw [penalty,abs_of_nonpos (by linarith : size x y ≤ 0), if_neg (by linarith : ¬ -size x y ≤ 1)]
      ring
    have hgain : -12 - |(cycle x).threshold| ≤ w y := by
      dsimp only [w,size,hit]
      nlinarith [neg_le_abs (cycle x).threshold, mul_nonneg p.1 (sub_nonneg.mpr p.2)]
    have hnegative := (gainBounds p.2 y).2.2.1 (by linarith)
    rw [if_neg hl,eq,((hr y).2 (le_of_not_gt hl)).2,hw']
    rw [hw'] at hnegative
    unfold av at hupper ⊢
    dsimp only at hupper ⊢
    rw [neg_div] at hlower
    refine ⟨rfl,?_,by linarith,fun _ => by linarith⟩
    rw [show -(C+12+|(cycle x).threshold|) = (-12-|(cycle x).threshold|) + -C by ring]
    exact add_le_add hgain (neg_le.mp hlower)


theorem floorPrice {x : X} (hx : (submitted ()).feasible d x)
    (hv : 0 ≤ ((submitted ()).value d x).1) : 1 ≤ (cycle x).threshold := by
  obtain ⟨hp,hy,hi⟩ := price hx hv
  rw [hy] at hp
  obtain ⟨_,hs,_,_,hr⟩ := rows hx
  rw [hy] at hs
  obtain ⟨n,hn⟩ := exists_nat_gt (1 - (cycle x).threshold)
  obtain ⟨g,C,hg,hC,a⟩ := extensionI hx n
  have aux (e : ℝ) (he : e ∈ box) := a (-e)
    (by change -1 ≤ e ∧ e ≤ 1 at he;linarith)
    (by change -1 ≤ e ∧ e ≤ 1 at he;linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hi' : Integrable (fun e : ℝ => -I x (-e)) law := by
    have h : Integrable (fun e : ℝ => -g (-e)) law := by
      apply (ci C).mono' (hg.comp measurable_id.neg).neg.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Icc] with e he
      change ‖-g (-e)‖ ≤ C
      rw [Real.norm_eq_abs, (aux e he).1,abs_of_nonneg (neg_nonneg.mpr (aux e he).2.2.1)]
      exact neg_le.mpr (aux e he).2.1
    apply h.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with e he
    exact congrArg Neg.neg (aux e he).1
  have hn' : 0 ≤ᵐ[law] (fun e : ℝ => -I x (-e)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with e he using neg_nonneg.mpr (aux e he).2.2.1
  have hv' : (∫ e : ℝ, -I x (-e) ∂law) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn')
    have heq : size x 6 = 0 := by norm_num [size,hit,hp]
    have heq' : gain 6 1 = 1 := by norm_num [gain,penalty,hit]
    rw [((hr 6).2 hs).2,hp,heq,heq',av] at hi
    simp only [zero_sub] at hi
    rw [integral_neg];linarith
  have he := (integral_eq_zero_iff_of_nonneg_ae hn' hi').mp hv'
  by_contra h
  have hs' := lt_of_not_ge h
  have he' : ∀ᵐ e : ℝ, e ∈ box → -I x (-e) = 0 := (ae_restrict_iff' measurableSet_Icc).mp he
  rw [ae_iff] at he'
  have hsub : Ioo (-1 : ℝ) (min 1 (-(cycle x).threshold)) ⊆
      {e : ℝ | ¬(e ∈ box → -I x (-e) = 0)} := by
    intro e he
    obtain ⟨hl,hr⟩ := lt_min_iff.mp he.2
    have hb : e ∈ box := ⟨he.1.le,hl.le⟩
    intro ht
    exact (ne_of_gt (neg_pos.mpr ((aux e hb).2.2.2 (by linarith)))) (ht hb)
  have hn0 := measure_mono_null hsub he'
  have hp' : 0 < volume (Ioo (-1 : ℝ) (min 1 (-(cycle x).threshold))) :=
    by rw [Real.volume_Ioo, ENNReal.ofReal_pos,sub_pos,lt_min_iff]; constructor <;> linarith
  exact hp'.ne' hn0


/- The first component is the benchmark cycle rate (7); the second is the
   finite profit (2) used in (3). Both are part of WholeReference.model.
   The manuscript's stationary_actions and stationary_finite_eval price the
   target Y(x), not the opening x. This test uses a deterministic initial
   backlog. It does not depend on hitting a singleton in a continuous law.
   The manuscript's optional certificate_test is not a data restriction
   (data_domain); the witness uses the 100-period horizon of its first environment. -/
theorem separation :
    (WholeReference.model ()).accepts d ∧ (submitted ()).accepts d ∧
    (WholeReference.model ()).sense = .max ∧ (submitted ()).sense = .max ∧
    (WholeReference.model ()).feasible d reference ∧
    (WholeReference.model ()).value d reference = (0,-9/100) ∧
    (∀ r, (WholeReference.model ()).feasible d r →
      ((WholeReference.model ()).value d r).1 ≤ 0) ∧
    (∀ x, (submitted ()).feasible d x → 0 ≤ ((submitted ()).value d x).1 →
      ((submitted ()).value d x).2 = -2/100) ∧
    ¬ ∃ x, (submitted ()).feasible d x ∧
      (submitted ()).value d x = (WholeReference.model ()).value d reference := by
  have ha : (WholeReference.model ()).accepts d := by
    norm_num [WholeReference.model,UniformStock.model,d]
  have hb (x : X) (hx : (submitted ()).feasible d x) (hv : 0 ≤ ((submitted ()).value d x).1) :
      ((submitted ()).value d x).2 = -2/100 := by
    obtain ⟨hp,hy,_⟩ := price hx hv
    rw [hy] at hp
    exact valueWhen hx (floorPrice hx hv) hy hp
  have h : (WholeReference.model ()).value d reference = (0,-9/100) := Prod.ext rate0 finite.2
  refine ⟨ha,True.intro,rfl,rfl,finite.1,h,optimal,hb,?_⟩
  rintro ⟨x,hx,e⟩
  have c := hb x hx (by rw [e,rate0])
  rw [e,finite.2] at c
  norm_num at c

end
end Retail41
#print axioms Retail41.separation
