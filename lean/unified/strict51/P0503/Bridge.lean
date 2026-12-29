import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: q用Fin 10编码，线路一二用false和true编码，情景用Fin 4编码；公开策略取历史动作函数，截止取p503Data.deadline，逐段累加候车及车程，目标取各策略首次准点到达概率的上确界。
-- ROWS: fix_instance,segment_range,layer_def,station_def,origin_dest,line_set,successor_unique,deadline_def,nominal_wait,nominal_ride,nominal_total,cumulative_nominal,success_iff_nominal,policy_set,objective
-- CAVEAT: 反例属于参考的一般连续网络域，单段网络本身不属于原稿十个分层实例；仅要求隐藏分层解释保持公开截止和策略，未规定的策略可测性及其余条件留给补全，不断言十个实例上的递推错误。

abbrev P503Model := ModelJudge.Model (WholeReference.Input p503Par)
  (WholeReference.Plan p503Par) (WholeReference.Value p503Par)

def p503WaitNom (a : Bool) : ℕ :=
  if a then 2 else 1

def p503RideNom (a : Bool) (s : Fin 4) : ℕ :=
  if a then 2 + s.val
  else if s.val < 2 then 1 + s.val else 6 + s.val

def p503TripSum : List (Bool × Fin 4) → ℕ
  | [] => 0
  | (a,s) :: xs => p503WaitNom a + p503RideNom a s + p503TripSum xs

-- 第一线四种总增量依次为2、3、9、10，第二线依次为4、5、6、7。
theorem p503TripSumEq (xs : List (Bool × Fin 4)) :
    p503TripSum xs = p503Elapsed xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨a,s⟩ := a
    cases a <;> by_cases hs : s.val < 2 <;>
      simp [p503TripSum, p503Elapsed, p503Duration, p503WaitNom,
        p503RideNom, ih, hs] <;> omega

-- 后继函数给出唯一下一站，非终点的每次上车把层号增加一。
inductive P503Route (L : ℕ) (J : ℕ → Set ℕ)
    (n : ℕ → ℕ → Bool → ℕ) :
    ℕ → ℕ → List (Bool × Fin 4) → Prop
  | dest : P503Route L J n L 0 []
  | step {k j : ℕ} {a : Bool} {s : Fin 4} {xs : List (Bool × Fin 4)}
      (hk : k < L) (hj : j ∈ J k)
      (tail : P503Route L J n (k + 1) (n k j a) xs) :
      P503Route L J n k j ((a,s) :: xs)

theorem p503RouteLayer {L : ℕ} {J : ℕ → Set ℕ}
    {n : ℕ → ℕ → Bool → ℕ} {k j : ℕ} {xs : List (Bool × Fin 4)}
    (h : P503Route L J n k j xs) : p503Layer k xs = L := by
  induction h with
  | dest => rfl
  | step _ _ _ ih => exact ih

-- none 表示从未到达，some t 表示首次到达时刻为 t。
def p503HitBy {Ω : Type} (τ : Ω → Option ℝ) (T : ℝ) : Set Ω :=
  {ω | ∃ t : ℝ, τ ω = some t ∧ t ≤ T}

def p503SourceLaw (L D : ℕ) (T : ℝ) (J : ℕ → Set ℕ)
    (n : ℕ → ℕ → Bool → ℕ) (v : ℝ) : Prop :=
  ∃ (Ω : Type) (Pr : Set Ω → ℝ) (τ : Ω → Option ℝ)
    (path : Ω → List (Bool × Fin 4)) (e : Ω → ℕ),
    Pr ∅ = 0 ∧
    (∀ ω t, τ ω = some t →
      0 ≤ t ∧ P503Route L J n 0 0 (path ω) ∧
      e ω = p503TripSum (path ω) ∧ (t ≤ T ↔ e ω ≤ D)) ∧
    v = Pr (p503HitBy τ T)

theorem p503SourceLawToPath {L D : ℕ} {T : ℝ} {J : ℕ → Set ℕ}
    {n : ℕ → ℕ → Bool → ℕ} {v : ℝ}
    (h : p503SourceLaw L D T J n v) : p503PathLaw L D v := by
  obtain ⟨Ω, Pr, τ, path, e, h0, hj, hv⟩ := h
  refine ⟨Ω, Pr, {ω | ∃ t : ℝ, τ ω = some t}, p503HitBy τ T,
    path, e, h0, ?_, ?_, hv⟩
  · intro ω hω
    obtain ⟨t, ht, _⟩ := hω
    exact ⟨t, ht⟩
  · intro ω hω
    obtain ⟨t, ht⟩ := hω
    obtain ⟨_, hr, he, hd⟩ := hj ω t ht
    refine ⟨p503RouteLayer hr, he.trans (p503TripSumEq _), ?_⟩
    constructor
    · rintro ⟨u, hu, huT⟩
      have hut : u = t := Option.some.inj (hu.symm.trans ht)
      exact hd.mp (hut ▸ huT)
    · intro hD
      exact ⟨t, ht, hd.mpr hD⟩

def p503SourceRows (π : WholeReference.Plan p503Par) (v : ℝ) : Prop :=
  ∃ (q : Fin 10) (L D : Fin 10 → ℕ) (T : Fin 10 → ℝ)
    (J : ℕ → Set ℕ) (n : ℕ → ℕ → Bool → ℕ)
    (policies : Set (WholeReference.Plan p503Par))
    (u : WholeReference.Plan p503Par → ℝ),
    (∀ i, 6 ≤ L i ∧ L i ≤ 89) ∧
    (∀ i, 0 < T i ∧ (D i : ℝ) ≤ T i ∧ T i < (D i : ℝ) + 1 ∧
      2 * T i = 2 * (D i : ℝ) + 1) ∧
    T q = p503Data.deadline ∧
    J 0 = {0} ∧ J (L q) = {0} ∧
    (∀ k, k ≤ L q → (J k).Finite) ∧
    (∀ k, k < L q → ∀ j ∈ J k, ∀ a, n k j a ∈ J (k + 1)) ∧
    π ∈ policies ∧
    (∀ ρ ∈ policies, p503SourceLaw (L q) (D q) (T q) J n (u ρ)) ∧
    v = sSup (u '' policies)

theorem p503RowsToFragment (π : WholeReference.Plan p503Par) (v : ℝ)
    (h : p503SourceRows π v) :
    p503FrozenFragment p503Data.deadline π v := by
  obtain ⟨q, L, D, T, J, n, policies, u, hL, hT, hq,
    _, _, _, _, hπ, hu, hv⟩ := h
  obtain ⟨hp, _, _, hd⟩ := hT q
  rw [hq] at hp hd
  refine ⟨q, L, D, policies, u, hL, hp, hd, hπ, ?_, Or.inr hv⟩
  intro ρ hρ
  exact p503SourceLawToPath (hu ρ hρ)

def p503Candidate (m : P503Model) : P503Model :=
  Bound.atInput m p503Data p503SourceRows

-- 参考策略首次到站即上车，到达后下车，四步成功概率为一。
-- 同一截止为五分之二的倒数，即5/2分钟，故D为2。
-- 原稿到达路径至少六段，每段至少两分钟，准点事件为空。
-- 对任意剩余行及隐藏变量的补全，逐策略概率和上确界均为零。
theorem strictResult : ∀ m : P503Model,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p503Par)
      (p503Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply verified.2.2.2.2 (p503Candidate m)
  intro x hx
  exact p503RowsToFragment _ _
    (Bound.rowHolds m p503Data p503SourceRows x hx)

end
#print axioms strictResult
