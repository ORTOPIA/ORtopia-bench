import WholeReference
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import PlanGraph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

-- TYPE: transfer
-- IDS: segment_range, station_def, line_set, successor_unique, deadline_def, nominal_wait, nominal_ride, prob_numerators, prob_def, nominal_total, delta_def, noise_budget, line_order, cumulative_nominal, success_iff_nominal, discrete_dp, remaining_segments, reach_def, optimal_action_def, boundary_fail, boundary_second, rational_value, initial_state
-- CLAIM: 仅承认正概率标称路径时，所有满足输入要求的分层问题，按边界选二时保留 Reach 上每个动作，按非平凡状态比较时允许任一最优动作；两种比较均证明公开图双向等价、精确有理最优值唯一、最多 2L 项扰动不改变准时判据。另给出完整动作在平局不强制选二时的参数族反例。
-- LINK: 比较分层离散递推与原稿对应离散公式，利用 boundary_second 显式等式唯一扩大动作域，不改 Reach 上已满足边界的动作。此处比较对象为自定义 layered503 与 withBoundary503，不包含 WholeReference.model 的一般连续网络、无限时间密度归一或任意连续历史策略。
-- 线路和乘车结果采用从零开始的 Fin 编号；线路 1 对应 Fin 中的 0，线路 2 对应 1。
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2700000

structure Data503 where
  L : ℕ
  D : ℕ
  width : ℕ → ℕ
  next : ℕ → ℕ → Fin 2 → ℕ
  m : ℕ → ℕ → Fin 2 → Fin 4 → ℕ

def T503 (d : Data503) : ℝ := d.D + 1/2
def delta503 (d : Data503) : ℝ := 1 / (8*d.L)
def wait503 (a : Fin 2) : ℕ := if a.val = 0 then 1 else 2
def ride503 (a : Fin 2) (s : Fin 4) : ℕ :=
  if a.val = 0 then if s.val = 0 then 1 else if s.val = 1 then 2 else if s.val = 2 then 8 else 9
  else s.val+2
def duration503 (a : Fin 2) (s : Fin 4) := wait503 a + ride503 a s
def probability503 (d : Data503) (k j : ℕ) (a : Fin 2) (s : Fin 4) : ℝ :=
  d.m k j a s / (32:ℝ)

def valid503 (d : Data503) : Prop :=
  6 ≤ d.L ∧ d.L ≤ 89 ∧ d.width 0 = 1 ∧ d.width d.L = 1 ∧
  (∀ k, k ≤ d.L → 0 < d.width k) ∧
  (∀ k j, k < d.L → j < d.width k → ∀ a, d.next k j a < d.width (k+1) ∧
    (∀ s, d.m k j a s ≤ 32) ∧ (∑ s, d.m k j a s) = 32 ∧
    (∑ s, probability503 d k j a s) = 1) ∧
  0 < T503 d ∧ (d.D:ℝ) ≤ T503 d ∧ T503 d < (d.D:ℝ)+1 ∧ 2*T503 d = 2*d.D+1 ∧
  0 < delta503 d ∧ (2*d.L:ℝ)*delta503 d = 1/4 ∧ 1+delta503 d < 2

theorem durationBounds503 (a : Fin 2) (s : Fin 4) :
    2 ≤ duration503 a s ∧ duration503 1 s ≤ 7 := by
  unfold duration503 ride503 wait503
  split_ifs <;> omega

-- 此分支只承认概率分子严格为正的标称路径。
inductive Path503 (d : Data503) : ℕ → ℕ → ℕ → Prop where
  | root : Path503 d 0 0 0
  | step {k j e : ℕ} (prior : Path503 d k j e) (hk : k < d.L) (hj : j < d.width k)
      (a : Fin 2) (s : Fin 4) (pos : 0 < d.m k j a s) :
      Path503 d (k+1) (d.next k j a) (e+duration503 a s)

theorem pathBound503 {d : Data503} {k j e : ℕ} (h : Path503 d k j e) :
    2*k ≤ e := by
  induction h with
  | root => exact le_rfl
  | step _ _ _ a s _ ih => have := (durationBounds503 a s).1; omega

structure Coord503 where
  k : ℕ
  j : ℕ
  e : ℕ

def reach503 (d : Data503) (x : Coord503) : Prop :=
  x.k < d.L ∧ x.j < d.width x.k ∧ Path503 d x.k x.j x.e ∧
  x.e + 2*(d.L-x.k) ≤ d.D

def boundary503 (d : Data503) (x : Coord503) : Prop :=
  x.k < d.L ∧ x.j < d.width x.k ∧ x.e + 7*(d.L-x.k) ≤ d.D

abbrev Rule503 (d : Data503) := {x // reach503 d x} → Fin 2

-- 额外读取的边界动作由原边界等式唯一指定。
abbrev Wider503 (d : Data503) := {x // reach503 d x ∨ boundary503 d x}

theorem uniqueWider503 (d : Data503) (a : Rule503 d)
    (agrees : ∀ x (h : reach503 d x), boundary503 d x → a ⟨x,h⟩ = 1) :
    ∃! b : Wider503 d → Fin 2,
      (∀ x (h : reach503 d x), b ⟨x,Or.inl h⟩ = a ⟨x,h⟩) ∧
      (∀ x (h : boundary503 d x), b ⟨x,Or.inr h⟩ = 1) := by
  classical
  let b : Wider503 d → Fin 2 := fun x => if h : reach503 d x.val then a ⟨x.val,h⟩ else 1
  have h1 : ∀ x (h : reach503 d x), b ⟨x,Or.inl h⟩ = a ⟨x,h⟩ :=
    fun x h => dif_pos h
  have h2 : ∀ x (h : boundary503 d x), b ⟨x,Or.inr h⟩ = 1 := by
    intro x h
    by_cases hr : reach503 d x
    · exact (h1 x hr).trans (agrees x hr h)
    · exact dif_neg hr
  refine ⟨b,⟨h1,h2⟩,?_⟩
  intro c hc
  funext z
  rcases z with ⟨x, hx⟩
  rcases hx with hr|hb
  · exact (hc.1 x hr).trans (h1 x hr).symm
  · exact (hc.2 x hb).trans (h2 x hb).symm



abbrev Table503 := ℕ → ℕ → ℕ → ℝ

def eval503 (d : Data503) (k j e : ℕ) (a : Fin 2) (f : ℕ → ℕ → ℝ) :=
  ∑ s : Fin 4, probability503 d k j a s * f (d.next k j a) (e+duration503 a s)

def terminal503 (d : Data503) (e : ℕ) : ℝ := if e ≤ d.D then 1 else 0

def DP503 (d : Data503) (V : Table503) : Prop :=
  (∀ e, V d.L 0 e = terminal503 d e) ∧
  ∀ k j e, k < d.L → j < d.width k →
    V k j e = max (eval503 d k j e 0 (V (k+1))) (eval503 d k j e 1 (V (k+1)))

def Q503 (d : Data503) : ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, _, _, e => if e ≤ d.D then 1 else 0
  | n+1,k,j,e =>
    let q := fun a => ∑ s : Fin 4, (d.m k j a s : ℚ)/32 *
      Q503 d n (k+1) (d.next k j a) (e + duration503 a s)
    max (q 0) (q 1)

def best503 (d : Data503) : Table503 :=
  fun k j e => (Q503 d (d.L-k) k j e : ℝ)

theorem bestRec503 (d : Data503) : DP503 d (best503 d) := by
  constructor
  · intro e
    by_cases h : e ≤ d.D <;> simp [best503,Q503,terminal503,h]
  · intro k j e hk _
    have hn : d.L - k = d.L-(k+1)+1 := by omega
    simp only [best503,hn,Q503,eval503,probability503]
    push_cast
    rfl

theorem nextOK503 {d : Data503} (hd : valid503 d) {k j : ℕ}
    (hk : k < d.L) (hj : j < d.width k) (a : Fin 2) :
    d.next k j a < d.width (k+1) ∧ (∑ s, probability503 d k j a s) = 1 := by
  have h := hd.2.2.2.2.2.1 k j hk hj a
  exact ⟨h.1,h.2.2.2⟩

theorem monoEval503 (d : Data503) (k j e : ℕ) (a : Fin 2) (f g : ℕ → ℕ → ℝ)
    (h : ∀ s, f (d.next k j a) (e+duration503 a s) ≤ g (d.next k j a) (e+duration503 a s)) :
    eval503 d k j e a f ≤ eval503 d k j e a g := by
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left (h s)
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem evalConst503 {d : Data503} (hd : valid503 d) {k j : ℕ}
    (hk : k < d.L) (hj : j < d.width k) (e : ℕ) (a : Fin 2)
    (f : ℕ → ℕ → ℝ) (z : ℝ)
    (h : ∀ s, f (d.next k j a) (e+duration503 a s) = z) :
    eval503 d k j e a f = z := by
  unfold eval503
  simp_rw [h]
  rw [← Finset.sum_mul,(nextOK503 hd hk hj a).2,one_mul]

theorem terminalStation503 (d : Data503) (hd : valid503 d) (j : ℕ)
    (hj : j < d.width d.L) : j = 0 := by
  rw [hd.2.2.2.1] at hj
  omega

theorem unique503 {d : Data503} (hd : valid503 d) {V : Table503} (hv : DP503 d V)
    (n k j e : ℕ) (hn : k+n=d.L) (hj : j < d.width k) :
    V k j e = best503 d k j e := by
  induction n generalizing k j e with
  | zero =>
    have h : k = d.L := by omega
    subst k
    have hz := terminalStation503 d hd j hj
    subst j
    exact (hv.1 e).trans ((bestRec503 d).1 e).symm
  | succ n ih =>
    have hk : k < d.L := by omega
    have h1 : ∀ a, eval503 d k j e a (V (k+1)) = eval503 d k j e a (best503 d (k+1)) := by
      intro a
      apply Finset.sum_congr rfl
      intro s _
      rw [ih _ _ _ (by omega : (k+1)+n=d.L) (nextOK503 hd hk hj a).1]
    rw [hv.2 _ _ _ hk hj,(bestRec503 d).2 _ _ _ hk hj,h1,h1]


theorem bounds503 {d : Data503} (hd : valid503 d) {V : Table503} (hv : DP503 d V)
    (n k j e : ℕ) (hn : k+n=d.L) (hj : j < d.width k) :
    (0 ≤ V k j e ∧ V k j e ≤ 1) ∧ (d.D < e+2*n → V k j e = 0) ∧
    (e+7*n ≤ d.D → V k j e = 1) := by
  induction n generalizing k j e with
  | zero =>
    have h : k = d.L := by omega
    subst k
    have hz := terminalStation503 d hd j hj
    subst j
    rw [hv.1]
    by_cases he : e ≤ d.D
    · simp [terminal503,he,not_lt.mpr he]
    · simp [terminal503,he]
  | succ n ih =>
    have hk : k < d.L := by omega
    have hstep : (k+1)+n=d.L := by omega
    have qb : ∀ a, 0 ≤ eval503 d k j e a (V (k+1)) ∧ eval503 d k j e a (V (k+1)) ≤ 1 := by
      intro a
      have safe := (nextOK503 hd hk hj a).1
      have lo := monoEval503 d k j e a (fun _ _ => 0) (V (k+1))
        (fun s => (ih _ _ _ hstep safe).1.1)
      have hi := monoEval503 d k j e a (V (k+1)) (fun _ _ => 1)
        (fun s => (ih _ _ _ hstep safe).1.2)
      rw [evalConst503 hd hk hj _ _ _ 0 (fun _ => rfl)] at lo
      rw [evalConst503 hd hk hj _ _ (fun _ _ => 1) 1 (fun _ => rfl)] at hi
      exact ⟨lo,hi⟩
    have ub := max_le (qb 0).2 (qb 1).2
    rw [hv.2 _ _ _ hk hj]
    refine ⟨⟨le_trans (qb 0).1 (le_max_left _ _),ub⟩,?_,?_⟩
    · intro fail
      have hz : ∀ a, eval503 d k j e a (V (k+1)) = 0 := by
        intro a
        apply evalConst503 hd hk hj
        intro s
        apply (ih _ _ _ hstep (nextOK503 hd hk hj a).1).2.1
        have := (durationBounds503 a s).1
        omega
      rw [hz,hz,max_self]
    · intro early
      have hit : eval503 d k j e 1 (V (k+1)) = 1 := by
        apply evalConst503 hd hk hj
        intro s
        apply (ih _ _ _ hstep (nextOK503 hd hk hj 1).1).2.2
        have := (durationBounds503 1 s).2
        omega
      exact le_antisymm ub (le_trans hit.ge (le_max_right _ _))

def chosen503 (d : Data503) (v : Table503) (x : Coord503) (a : Fin 2) :=
  eval503 d x.k x.j x.e a (v (x.k+1)) = v x.k x.j x.e

theorem boundaryOpt503 {d : Data503} (hd : valid503 d) {V : Table503} (hv : DP503 d V)
    (x : Coord503) (hb : boundary503 d x) :
    V x.k x.j x.e = 1 ∧ chosen503 d V x 1 := by
  obtain ⟨hk,hj,early⟩ := hb
  have one := (bounds503 hd hv _ _ _ _ (Nat.add_sub_of_le hk.le) hj).2.2 early
  refine ⟨one,?_⟩
  unfold chosen503
  rw [one]
  apply evalConst503 hd hk hj
  intro s
  apply (bounds503 hd hv (d.L-(x.k+1)) (x.k+1) _ _ (by omega)
    (nextOK503 hd hk hj 1).1).2.2
  have := (durationBounds503 1 s).2
  omega

theorem noise503 (d : Data503) (hd : valid503 d)
    (e m : ℕ) (hm : m ≤ 2*d.L) (u : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ delta503 d) :
    (0 ≤ ∑ i, u i) ∧ ((∑ i, u i) ≤ 1/4) ∧
    ((e:ℝ) + ∑ i, u i ≤ T503 d ↔ e ≤ d.D) := by
  have hd0 := hd.2.2.2.2.2.2.2.2.2.2.1
  have budget := hd.2.2.2.2.2.2.2.2.2.2.2.1
  have h0 : 0 ≤ ∑ i, u i := Finset.sum_nonneg (fun i _ => (hu i).1)
  have h1 : (∑ i, u i) ≤ 1/4 := by
    calc
      _ ≤ ∑ _i : Fin m, delta503 d := Finset.sum_le_sum (fun i _ => (hu i).2)
      _ = (m:ℝ)*delta503 d := by simp
      _ ≤ (2*d.L:ℝ)*delta503 d := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hd0.le
      _ = _ := budget
  refine ⟨h0,h1,?_⟩
  unfold T503
  constructor
  · intro h
    by_contra fail
    have : (d.D:ℝ)+1 ≤ e := by exact_mod_cast (show d.D + 1 ≤ e by omega)
    linarith
  · intro h
    have : (e:ℝ) ≤ d.D := by exact_mod_cast h
    linarith


def extra503 (d : Data503) (v : Table503) :=
  (∀ k j e, k ≤ d.L → j < d.width k →
    0 ≤ v k j e ∧ v k j e ≤ 1 ∧ (∃ q : ℚ, v k j e = q) ∧
     (d.D < e+2*(d.L-k) → v k j e = 0)) ∧
   ∀ x, boundary503 d x → v x.k x.j x.e = 1

theorem extraFromDP503 {d : Data503} (hd : valid503 d) {v : Table503} (hv : DP503 d v) :
    extra503 d v := by
  constructor
  · intro k j e hk hj
    have h := bounds503 hd hv _ _ _ e (Nat.add_sub_of_le hk) hj
    exact ⟨h.1.1,h.1.2,⟨_,unique503 hd hv _ _ _ _ (Nat.add_sub_of_le hk) hj⟩,h.2.1⟩
  · intro x hb
    exact (boundaryOpt503 hd hv x hb).1

def onReach503 (d : Data503) (v : Table503) (a : Rule503 d) : Prop :=
  ∀ x (h : reach503 d x), chosen503 d v x (a ⟨x,h⟩)

def forced503 (d : Data503) (a : Rule503 d) : Prop :=
  ∀ x (h : reach503 d x), boundary503 d x → a ⟨x,h⟩ = 1

abbrev WideRule503 (d : Data503) := Wider503 d → Fin 2

def restrict503 (d : Data503) (b : WideRule503 d) : Rule503 d :=
  fun x => b ⟨x.val,Or.inl x.property⟩

def GLM503 (d : Data503) (v : Table503) (b : WideRule503 d) :=
  DP503 d v ∧ extra503 d v ∧ onReach503 d v (restrict503 d b) ∧
    ∀ x (h : boundary503 d x), b ⟨x,Or.inr h⟩ = 1

theorem onBoundary503 {d : Data503} {v : Table503} {b : WideRule503 d}
    (hb : GLM503 d v b) : forced503 d (restrict503 d b) :=
  fun x _ h => hb.2.2.2 x h

theorem bijection503 {d : Data503} (hd : valid503 d) (v : Table503) (a : Rule503 d) :
    (DP503 d v ∧ onReach503 d v a ∧ forced503 d a) ↔
    ∃! b : WideRule503 d, GLM503 d v b ∧ restrict503 d b = a := by
  constructor
  · rintro ⟨hv,ha,hf⟩
    obtain ⟨b,⟨hr,hs⟩,hu⟩ := uniqueWider503 d a hf
    have hba : restrict503 d b = a := by
      funext x
      exact hr x.val x.property
    refine ⟨b,⟨⟨hv,extraFromDP503 hd hv,by rw [hba]; exact ha,hs⟩,hba⟩,?_⟩
    rintro c ⟨hc,eq⟩
    apply hu
    exact ⟨fun x h => congrFun eq ⟨x,h⟩,hc.2.2.2⟩
  · rintro ⟨b,⟨hb,eq⟩,_⟩
    subst a
    exact ⟨hb.1,hb.2.2.1,onBoundary503 hb⟩

def normalize503 (d : Data503) (a : Rule503 d) : Rule503 d := by
  classical exact fun x => if boundary503 d x.val then 1 else a x

theorem normalizeOK503 {d : Data503} (hd : valid503 d) {v : Table503} (hv : DP503 d v)
    {a : Rule503 d} (ha : onReach503 d v a) :
    onReach503 d v (normalize503 d a) ∧ forced503 d (normalize503 d a) ∧
      (∀ x : {q // reach503 d q}, ¬ boundary503 d x.val → normalize503 d a x = a x) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    by_cases hb : boundary503 d x
    · simpa [normalize503,hb] using (boundaryOpt503 hd hv x hb).2
    · simpa [normalize503,hb] using ha x hx
  · intro x hx hb
    simp [normalize503,hb]
  · intro x h
    simp [normalize503,h]

abbrev Public503 := Coord503 → Option (Fin 2)

def visible503 (hide : Bool) (d : Data503) (a : Rule503 d) : Public503 := by
  classical
  exact fun x => if h : reach503 d x then
    (if hide = true ∧ boundary503 d x then none else some (a ⟨x,h⟩)) else none

def layered503 (force hide : Bool) : ModelJudge.Model Data503 Public503 ℝ where
  Raw := fun d => Table503 × Rule503 d
  accepts := valid503
  feasible := fun d x => DP503 d x.1 ∧ onReach503 d x.1 x.2 ∧ (force = true → forced503 d x.2)
  observe := fun d x => visible503 hide d x.2
  value := fun _ x => x.1 0 0 0
  sense := .max

def withBoundary503 (hide : Bool) : ModelJudge.Model Data503 Public503 ℝ where
  Raw := fun d => Table503 × WideRule503 d
  accepts := valid503
  feasible := fun d x => GLM503 d x.1 x.2
  observe := fun d x => visible503 hide d (restrict503 d x.2)
  value := fun _ x => x.1 0 0 0
  sense := .max

theorem graph503 (force hide : Bool) (hcase : force = true ∨ hide = true) :
    PlanGraph.Equivalent (layered503 force hide) (withBoundary503 hide) := by
  refine ⟨rfl,?_⟩
  intro d hd q z
  change valid503 d at hd
  constructor
  · rintro ⟨⟨v,a⟩,⟨hv,ha,hf⟩,ho,hz⟩
    change visible503 hide d a = q at ho
    have existsMatching : ∃ r, onReach503 d v r ∧ forced503 d r ∧ visible503 hide d r = q := by
      rcases hcase with h|h
      · exact ⟨a,ha,hf h,ho⟩
      · subst hide
        obtain ⟨h1,h2,h3⟩ := normalizeOK503 hd hv ha
        refine ⟨normalize503 d a,h1,h2,?_⟩
        rw [← ho]
        funext x
        by_cases hr : reach503 d x
        · by_cases hb : boundary503 d x
          · simp [visible503,hr,hb]
          · simp [visible503,hr,hb,normalize503]
        · simp [visible503,hr]
    obtain ⟨r,h1,h2,h3⟩ := existsMatching
    obtain ⟨b,⟨hb,he⟩,_⟩ := (bijection503 hd v r).mp ⟨hv,h1,h2⟩
    refine ⟨⟨v,b⟩,hb,?_,hz⟩
    change visible503 hide d (restrict503 d b) = q
    rw [he]
    exact h3
  · rintro ⟨⟨v,b⟩,hb,ho,hz⟩
    change GLM503 d v b at hb
    exact ⟨⟨v,restrict503 d b⟩,⟨hb.1,hb.2.2.1,fun _ => onBoundary503 hb⟩,ho,hz⟩


theorem choiceUpper503 {d : Data503} {v : Table503} (hv : DP503 d v) (x : Coord503)
    (a : Fin 2) (hk : x.k < d.L) (hj : x.j < d.width x.k) :
    eval503 d x.k x.j x.e a (v (x.k+1)) ≤ v x.k x.j x.e := by
  rw [hv.2 _ _ _ hk hj]
  rcases (show a=0 ∨ a=1 from (by decide : ∀ i : Fin 2, i=0 ∨ i=1) a) with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem chosenIsArgmax503 {d : Data503} {v : Table503} (hv : DP503 d v) (x : Coord503)
    (a : Fin 2) (hk : x.k < d.L) (hj : x.j < d.width x.k) :
    chosen503 d v x a ↔ ∀ b, eval503 d x.k x.j x.e b (v (x.k+1)) ≤
        eval503 d x.k x.j x.e a (v (x.k+1)) := by
  constructor
  · intro h b
    unfold chosen503 at h
    rw [h]
    exact choiceUpper503 hv x b hk hj
  · intro h
    apply le_antisymm (choiceUpper503 hv x a hk hj)
    rw [hv.2 _ _ _ hk hj]
    exact max_le (h 0) (h 1)

def greedy503 (d : Data503) (v : Table503) : Rule503 d :=
  fun y => let x := y.val
           if eval503 d x.k x.j x.e 1 (v (x.k+1)) ≤ eval503 d x.k x.j x.e 0 (v (x.k+1))
           then 0 else 1

theorem greedyOK503 {d : Data503} {v : Table503} (hv : DP503 d v) :
    onReach503 d v (greedy503 d v) := by
  intro x h
  unfold chosen503
  rw [hv.2 _ _ _ h.1 h.2.1]
  dsimp only [greedy503]
  split_ifs with ht
  · exact (max_eq_left ht).symm
  · exact (max_eq_right (le_of_not_ge ht)).symm

theorem zeroSite503 {d : Data503} (hd : valid503 d) : 0 < d.width 0 := by
  rw [hd.2.2.1]
  exact Nat.zero_lt_one

theorem existsJoint503 {d : Data503} (hd : valid503 d) (hide : Bool) :
    ∃ q, PlanGraph.Reachable (layered503 true hide) d q (best503 d 0 0 0) ∧
      PlanGraph.Reachable (withBoundary503 hide) d q (best503 d 0 0 0) := by
  let a := normalize503 d (greedy503 d (best503 d))
  have h := normalizeOK503 hd (bestRec503 d) (greedyOK503 (bestRec503 d))
  let q := visible503 hide d a
  have hr : PlanGraph.Reachable (layered503 true hide) d q (best503 d 0 0 0) :=
    ⟨⟨best503 d,a⟩,⟨bestRec503 d,h.1,fun _ => h.2.1⟩,rfl,rfl⟩
  exact ⟨q,hr,((graph503 true hide (Or.inl rfl)).2 d hd q _).mp hr⟩

theorem onlyValue503 {d : Data503} (hd : valid503 d) (force hide : Bool) (q z)
    (hr : PlanGraph.Reachable (layered503 force hide) d q z) :
    z = best503 d 0 0 0 := by
  obtain ⟨⟨v,a⟩,⟨hv,_,_⟩,_,hz⟩ := hr
  exact hz.symm.trans (unique503 hd hv d.L 0 0 0 (zero_add d.L) (zeroSite503 hd))

-- 任意依赖过去线路及乘车结果的离散策略。当前动作选择在本段随机结果之前。
abbrev Past503 := List (Fin 2 × Fin 4)
abbrev Policy503 := Past503 → Coord503 → Fin 2
def reward503 (d : Data503) (π : Policy503) : ℕ → ℕ → ℕ → ℕ → Past503 → ℝ
  | 0, _, _, e, _ => terminal503 d e
  | n+1, k, j, e, history =>
    let a := π history ⟨k,j,e⟩
    ∑ s, probability503 d k j a s *
        reward503 d π n (k+1) (d.next k j a) (e+duration503 a s) ((a,s)::history)

theorem dominates503 {d : Data503} (hd : valid503 d) {v : Table503} (hv : DP503 d v)
    (π : Policy503) (n k j e : ℕ) (history : Past503) (hn : k+n=d.L)
    (hj : j < d.width k) : 0 ≤ reward503 d π n k j e history ∧
      reward503 d π n k j e history ≤ v k j e := by
  induction n generalizing k j e history with
  | zero =>
    have h : k = d.L := by omega
    subst k
    have hz := terminalStation503 d hd j hj
    subst j
    rw [hv.1,reward503]
    unfold terminal503
    split_ifs <;> norm_num
  | succ n ih =>
    have hk : k < d.L := by omega
    let a := π history ⟨k,j,e⟩
    have hn' : (k+1)+n=d.L := by omega
    have hj' := (nextOK503 hd hk hj a).1
    rw [reward503]
    constructor
    · apply Finset.sum_nonneg
      intro s _
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num))
        (ih _ _ _ _ hn' hj').1
    · refine le_trans ?_ (choiceUpper503 hv ⟨k,j,e⟩ a hk hj)
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (ih _ _ _ _ hn' hj').2
        (div_nonneg (Nat.cast_nonneg _) (by norm_num))

def agrees503 (d : Data503) (π : Policy503) (a : Rule503 d) :=
  ∀ history x (h : reach503 d x), π history x = a ⟨x,h⟩

def enact503 (d : Data503) (a : Rule503 d) : Policy503 := by
  classical exact fun _ x => if h : reach503 d x then a ⟨x,h⟩ else 0

theorem enactOK503 (d : Data503) (a : Rule503 d) : agrees503 d (enact503 d a) a := by
  intro history x h
  simp [enact503,h]

theorem attains503 {d : Data503} (hd : valid503 d) {v : Table503} (hv : DP503 d v)
    {a : Rule503 d} (ha : onReach503 d v a) {π : Policy503} (hp : agrees503 d π a)
    (n k j e : ℕ) (history : Past503) (hn : k+n=d.L) (hj : j < d.width k)
    (path : Path503 d k j e) : reward503 d π n k j e history = v k j e := by
  induction n generalizing k j e history with
  | zero =>
    have h : k = d.L := by omega
    subst k
    have hz := terminalStation503 d hd j hj
    subst j
    exact (hv.1 e).symm
  | succ n ih =>
    have hk : k < d.L := by omega
    by_cases fail : d.D < e+2*(n+1)
    · have h0 := (bounds503 hd hv _ _ _ _ hn hj).2.1 fail
      obtain ⟨lo,hi⟩ := dominates503 hd hv π _ _ _ e history hn hj
      exact le_antisymm hi (h0.le.trans lo)
    · have hr : reach503 d ⟨k,j,e⟩ := ⟨hk,hj,path,by dsimp; omega⟩
      let act := π history ⟨k,j,e⟩
      have good : chosen503 d v ⟨k,j,e⟩ act := by
        change chosen503 d v ⟨k,j,e⟩ (π history ⟨k,j,e⟩)
        rw [hp history _ hr]
        exact ha _ hr
      rw [reward503]
      refine Eq.trans ?_ good
      apply Finset.sum_congr rfl
      intro s _
      by_cases hm : 0 < d.m k j act s
      · exact congrArg (fun z => probability503 d k j act s * z)
          (ih _ _ _ ((act,s)::history) (by omega : (k+1)+n=d.L)
            (nextOK503 hd hk hj act).1 (Path503.step path hk hj act s hm))
      · change probability503 d k j act s * _ = probability503 d k j act s * _
        have hz : probability503 d k j act s = 0 := by
          simp [probability503,Nat.eq_zero_of_not_pos hm]
        rw [hz,zero_mul,zero_mul]

theorem optimum503 {d : Data503} (hd : valid503 d) {v : Table503} (hv : DP503 d v)
    {a : Rule503 d} (ha : onReach503 d v a) :
    reward503 d (enact503 d a) d.L 0 0 0 [] = v 0 0 0 ∧
    ∀ π, reward503 d π d.L 0 0 0 [] ≤ v 0 0 0 := by
  have hj := zeroSite503 hd
  exact ⟨attains503 hd hv ha (enactOK503 d a) _ _ _ _ [] (zero_add d.L) hj Path503.root,
    fun π => (dominates503 hd hv π _ _ _ 0 [] (zero_add d.L) hj).2⟩


-- 当题面只要求任一最优动作时，强制并列最优时选择第二条线路会缩小完整动作图。
-- 这个命题量化整个满足 10L≤D 的参数族，不使用数值实例。
theorem tie503 {d : Data503} (hd : valid503 d) (room : 10*d.L ≤ d.D) :
    ∃ q, PlanGraph.Reachable (layered503 false false) d q (best503 d 0 0 0) ∧
      ¬ PlanGraph.Reachable (withBoundary503 false) d q (best503 d 0 0 0) := by
  have hk : 0 < d.L := by have := hd.1; omega
  have hj := zeroSite503 hd
  have hb : boundary503 d ⟨0,0,0⟩ := ⟨hk,hj,by dsimp;omega⟩
  have hr : reach503 d ⟨0,0,0⟩ := ⟨hk,hj,Path503.root,by dsimp;omega⟩
  have hfirst : eval503 d 0 0 0 0 (best503 d (0+1)) = 1 := by
    apply evalConst503 hd hk hj
    intro s
    apply (bounds503 hd (bestRec503 d) (d.L-1) _ _ _ (by omega : 0+1+(d.L-1)=d.L)
      (nextOK503 hd hk hj 0).1).2.2
    have htime : duration503 0 s ≤ 10 := by
      unfold duration503 wait503 ride503; split_ifs <;> omega
    omega
  have hsecond : eval503 d 0 0 0 1 (best503 d (0+1)) = 1 := by
    obtain ⟨h,h'⟩ := boundaryOpt503 hd (bestRec503 d) _ hb
    exact h'.trans h
  let a := greedy503 d (best503 d)
  have h0 : a ⟨⟨0,0,0⟩,hr⟩ = 0 := by
    exact if_pos (hsecond.le.trans hfirst.ge)
  let q := visible503 false d a
  refine ⟨q,⟨⟨best503 d,a⟩,⟨bestRec503 d,greedyOK503 (bestRec503 d),by simp⟩,rfl,rfl⟩,?_⟩
  rintro ⟨⟨v,b⟩,hf,ho,_⟩
  change GLM503 d v b at hf
  have h1 := onBoundary503 hf _ hr hb
  change visible503 false d (restrict503 d b) = visible503 false d a at ho
  have he := congrFun ho ⟨0,0,0⟩
  simp [visible503,hr,h1,h0] at he

theorem objectiveImage503 {d : Data503} (hd : valid503 d) (force hide : Bool) (z : ℝ) :
    ((∃ q, PlanGraph.Reachable (layered503 force hide) d q z) ↔ z = best503 d 0 0 0) ∧
    ((∃ q, PlanGraph.Reachable (withBoundary503 hide) d q z) ↔ z = best503 d 0 0 0) := by
  have h := existsJoint503 hd hide
  constructor
  · constructor
    · rintro ⟨q,hq⟩
      exact onlyValue503 hd force hide q z hq
    · rintro rfl
      obtain ⟨q,⟨x,⟨hv,ha,hf⟩,ho,hz⟩,_⟩ := h
      exact ⟨q,x,⟨hv,ha,fun _ => hf rfl⟩,ho,hz⟩
  · constructor
    · rintro ⟨q,hq⟩
      exact onlyValue503 hd true hide q z (((graph503 true hide (Or.inl rfl)).2 d hd q z).mpr hq)
    · rintro rfl
      obtain ⟨q,_,hb⟩ := h
      exact ⟨q,hb⟩

theorem preserve503 {d : Data503} (hd : valid503 d) {v : Table503} (hv : DP503 d v)
    {a : Rule503 d} (ha : onReach503 d v a) :
    (∃! b, GLM503 d v b ∧ restrict503 d b = normalize503 d a) ∧
    (∀ x : {q // reach503 d q}, ¬ boundary503 d x.val → normalize503 d a x = a x) ∧
    reward503 d (enact503 d a) d.L 0 0 0 [] =
      reward503 d (enact503 d (normalize503 d a)) d.L 0 0 0 [] := by
  obtain ⟨h1,h2,h3⟩ := normalizeOK503 hd hv ha
  exact ⟨(bijection503 hd v _).mp ⟨hv,h1,h2⟩,h3,
    (optimum503 hd hv ha).1.trans (optimum503 hd hv h1).1.symm⟩


theorem verified :
    PlanGraph.Equivalent (layered503 true false) (withBoundary503 false) ∧
    PlanGraph.Equivalent (layered503 false true) (withBoundary503 true) ∧
    ∀ d : Data503, valid503 d →
      DP503 d (best503 d) ∧
      (∀ force hide z,
        ((∃ q, PlanGraph.Reachable (layered503 force hide) d q z) ↔ z = best503 d 0 0 0) ∧
        ((∃ q, PlanGraph.Reachable (withBoundary503 hide) d q z) ↔ z = best503 d 0 0 0)) ∧
      (∀ v a, (DP503 d v ∧ onReach503 d v a ∧ forced503 d a) ↔
        ∃! b, GLM503 d v b ∧ restrict503 d b = a) ∧
      (∀ v, DP503 d v →
        extra503 d v ∧
        (∀ k j e, k ≤ d.L → j < d.width k → v k j e = best503 d k j e) ∧
        (∀ x, boundary503 d x → v x.k x.j x.e = 1 ∧ chosen503 d v x 1) ∧
        (∀ x a, x.k < d.L → x.j < d.width x.k →
          (chosen503 d v x a ↔ ∀ b,
            eval503 d x.k x.j x.e b (v (x.k+1)) ≤ eval503 d x.k x.j x.e a (v (x.k+1)))) ∧
        (∀ a, onReach503 d v a →
          (reward503 d (enact503 d a) d.L 0 0 0 [] = v 0 0 0 ∧
            ∀ π, reward503 d π d.L 0 0 0 [] ≤ v 0 0 0) ∧
          (∃! b, GLM503 d v b ∧ restrict503 d b = normalize503 d a) ∧
          (∀ x : {q // reach503 d q}, ¬ boundary503 d x.val → normalize503 d a x = a x) ∧
          reward503 d (enact503 d a) d.L 0 0 0 [] =
            reward503 d (enact503 d (normalize503 d a)) d.L 0 0 0 [])) ∧
      (∀ e m : ℕ, m ≤ 2*d.L → ∀ u : Fin m → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ delta503 d) →
        (0 ≤ ∑ i, u i) ∧ ((∑ i, u i) ≤ 1/4) ∧
        ((e:ℝ) + ∑ i, u i ≤ T503 d ↔ e ≤ d.D)) ∧
      (10*d.L ≤ d.D →
        ∃ q, PlanGraph.Reachable (layered503 false false) d q (best503 d 0 0 0) ∧
          ¬ PlanGraph.Reachable (withBoundary503 false) d q (best503 d 0 0 0)) := by
  refine ⟨graph503 true false (Or.inl rfl),graph503 false true (Or.inr rfl),?_⟩
  intro d hd
  refine ⟨bestRec503 d,objectiveImage503 hd,bijection503 hd,?_,noise503 d hd,tie503 hd⟩
  intro v hv
  refine ⟨extraFromDP503 hd hv,?_,boundaryOpt503 hd hv,chosenIsArgmax503 hv,?_⟩
  · intro k j e hk hj
    exact unique503 hd hv _ _ _ _ (Nat.add_sub_of_le hk) hj
  · intro a ha
    exact ⟨optimum503 hd hv ha,preserve503 hd hv ha⟩


end
#check _root_.verified
#print axioms verified
