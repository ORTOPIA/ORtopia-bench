namespace Episodes40
open Finset Classical Set
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
attribute [local instance low] Classical.propDecidable
variable {A J B E : Type}

-- One customer at one routing event. The previous action is absent in episode 1.
-- For a waiting job, "old" is its current virtual queue. For a busy job, it
-- denotes the actual server. The draw is conditional on the observed record.
inductive Stage
| arrival | waiting | inService
deriving DecidableEq

def redraw (stage : Stage) (prev : Option A) (now : A) : Prop :=
  stage = .arrival ∨ (stage = .waiting ∧ ∃ a, prev = some a ∧ a ≠ now)

def paperRoute (stage : Stage) (prev : Option A) (now : A) (old fresh : J) : J :=
  match stage with
  | .arrival => fresh
  | .inService => old
  | .waiting => match prev with
    | none => old
    | some a => if a = now then old else fresh

def translatedRoute (stage : Stage) (prev : Option A) (now : A) (old fresh : J) : J :=
  if redraw stage prev now then fresh else old

theorem pathRoute (stage : Stage) (prev : Option A) (now : A) (old fresh : J) :
    paperRoute stage prev now old fresh = translatedRoute stage prev now old fresh := by
  cases stage <;> cases prev <;> simp [paperRoute,translatedRoute,redraw]

theorem route [Fintype J] (stage : Stage) (prev : Option A) (now : A) (old : J)
    (x : J → ℝ) (r : ℝ) (hr : 0 < r) (nn : ∀ j,0 ≤ x j) (row : (∑ j,x j) = r) :
    (∀ j,0 ≤ x j / r) ∧ (∑ j,x j / r) = 1 ∧
    ∀ j, (∑ fresh, if paperRoute stage prev now old fresh = j then x fresh / r else 0) =
      if redraw stage prev now then x j / r else if old = j then 1 else 0 := by
  have one : (∑ j,x j / r) = 1 := by rw [← sum_div,row,div_self hr.ne']
  refine ⟨fun j => div_nonneg (nn j) hr.le, one, ?_⟩
  intro j
  by_cases new : redraw stage prev now
  · simp [pathRoute,translatedRoute,new]
  · by_cases h : old = j <;> simp [pathRoute,translatedRoute,new,h,one]

-- The key is original arrival time, with any common deterministic tie-breaker.
-- The queue consists of the waiting jobs routed to one server after the draw.
def dispatch (idle : Bool) (Q : List B) : Option B × List B :=
  if idle then (Q.head?,Q.tail) else (none,Q)

def eligible {K : Type} [LinearOrder K] (key : B → K)
    (idle : Bool) (Q : List B) (b : B) :=
  idle = true ∧ b ∈ Q ∧ ∀ c ∈ Q, key b ≤ key c

theorem fcfs {K : Type} [LinearOrder K] (key : B → K)
    (idle : Bool) (Q : List B) (sorted : Q.Pairwise (fun b c => key b < key c)) :
    (∀ b, (dispatch idle Q).1 = some b ↔ eligible key idle Q b) ∧
    (∀ b, b ∈ (dispatch idle Q).2 ↔ b ∈ Q ∧ (dispatch idle Q).1 ≠ some b) := by
  cases idle
  · simp [dispatch,eligible]
  cases Q with
  | nil => simp [dispatch,eligible]
  | cons a l =>
    have h := (List.pairwise_cons.mp sorted).1
    constructor
    · intro b
      change some a = some b ↔ _
      constructor
      · intro e
        have eq : a = b := Option.some.inj e
        subst b
        refine ⟨rfl, List.mem_cons.mpr (Or.inl rfl),?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl|hc
        · exact le_rfl
        · exact (h c hc).le
      · rintro ⟨_,hb,le⟩
        rcases List.mem_cons.mp hb with rfl|hb
        · rfl
        · exact False.elim ((h b hb).not_le (le a (List.mem_cons.mpr (Or.inl rfl))))
    · intro b
      change b ∈ l ↔ b ∈ a::l ∧ some a ≠ some b
      constructor
      · intro hb
        exact ⟨List.mem_cons.mpr (Or.inr hb),fun e => (h b hb).ne (congrArg key (Option.some.inj e))⟩
      · rintro ⟨hb,ne⟩
        exact (List.mem_cons.mp hb).resolve_left (fun e => ne (congrArg some e.symm))

-- Counts are cumulative completions on their actual lines at the two episode
-- boundaries. No test involves the start episode or the current action support.
-- Internally the observation stream starts at zero.
def roll (before after : ℕ) (y : ℕ → ℝ) : ℕ × ℝ :=
  (before + (after - before),
   (∑ n ∈ Finset.range before, y n) + ∑ k ∈ Finset.range (after - before), y (before+k))
def collect (before after : ℕ) (y : ℕ → ℝ) : ℕ × ℝ :=
  (after,(∑ n ∈ Finset.range before,y n) + ∑ n ∈ Finset.Ico before after,y n)

theorem update (before after : E → ℕ) (y : E → ℕ → ℝ) (h : ∀ e, before e ≤ after e) :
    ∀ e, roll (before e) (after e) (y e) = collect (before e) (after e) (y e) ∧
      collect (before e) (after e) (y e) = (after e, ∑ n ∈ Finset.range (after e), y e n) := by
  intro e; unfold collect roll
  constructor
  · rw [Nat.add_sub_of_le (h e),Finset.sum_Ico_eq_sum_range]
  · rw [Finset.sum_range_add_sum_Ico _ (h e)]

-- Interpret the job order as arrival time then a fixed tie breaker. The same
-- order is retained across reallocations, irrespective of the action change.
def queue [LinearOrder B] (jobs : Finset B) (st : B → Stage) (prev : Option A)
    (now : A) (old fresh : B → J) (j : J) : List B :=
  (jobs.filter (fun b => st b ≠ .inService ∧
    paperRoute (st b) prev now (old b) (fresh b) = j)).sort (· ≤ ·)
theorem rebuild [LinearOrder B] (jobs : Finset B) (st : B → Stage) (prev : Option A)
    (now : A) (old fresh : B → J) (j : J) (idle : Bool) :
    let Q := queue jobs st prev now old fresh j
    (∀ b, b ∈ Q ↔ b ∈ jobs ∧ st b ≠ .inService ∧
      translatedRoute (st b) prev now (old b) (fresh b) = j) ∧
    (∀ b, (dispatch idle Q).1 = some b ↔ eligible id idle Q b) ∧
    (∀ b, b ∈ (dispatch idle Q).2 ↔ b ∈ Q ∧ (dispatch idle Q).1 ≠ some b) := by
  intro Q
  refine ⟨?_,fcfs id idle Q (Finset.sort_sorted_lt (jobs.filter (fun b => st b ≠ .inService ∧
    paperRoute (st b) prev now (old b) (fresh b) = j)))⟩
  intro b
  simp only [Q,queue,mem_sort,mem_filter,pathRoute]

-- Service completion is counted at the right boundary, even if it was
-- initiated before the episode. Both definitions include every line.
def cumulative [Fintype B] (line : B → E) (finish : B → ℝ) (e : E) (t : ℝ) :=
  ∑ b : B, if line b = e ∧ finish b ≤ t then 1 else 0
def interval [Fintype B] (line : B → E) (finish : B → ℝ) (e : E) (s t : ℝ) :=
  ∑ b : B, if line b = e ∧ s < finish b ∧ finish b ≤ t then 1 else 0

theorem completion [Fintype B] (line : B → E) (finish : B → ℝ) {s t : ℝ} (st : s ≤ t) (e : E) :
    cumulative line finish e s + interval line finish e s t = cumulative line finish e t := by
  unfold cumulative interval
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases l : line b = e
  · by_cases h : finish b ≤ s
    · simp [l,h,h.trans st,not_lt.mpr h]
    · simp [l,h,lt_of_not_ge h]
  · simp [l]

-- At zero observations, the estimator in (31) is unused. It can be stored
-- as its initialized value while the UCB in (32) remains infinite.
def stored (q : ℕ × ℝ) : ℝ := if q.1 = 0 then 0 else q.2 / q.1
def paperLine (k : ℕ) (q : ℕ × ℝ) : ℝ≥0∞ :=
  if 0 < q.1 then ENNReal.ofReal (q.2 / q.1 + Real.sqrt (Real.log k / q.1)) else ⊤
def translatedLine (k : ℕ) (q : ℕ × ℝ) : ℝ≥0∞ :=
  if q.1 = 0 then ⊤ else ENNReal.ofReal (stored q + Real.sqrt (Real.log k / q.1))

theorem lineIndex (k : ℕ) (q : ℕ × ℝ) :
    paperLine k q = translatedLine k q ∧
    (q.1 = 0 → stored q = 0 ∧ translatedLine k q = ⊤) ∧
    (0 < q.1 → stored q = q.2 / q.1) := by
  rcases Nat.eq_zero_or_pos q.1 with h|h
  · simp [paperLine,translatedLine,stored,h]
  · simp [paperLine,translatedLine,stored,h,h.ne']

variable [Fintype E]
def paperIndex (x : E → ℝ) (v : E → ℝ≥0∞) :=
  ∑ e ∈ Finset.univ.filter (fun e => 0 < x e), ENNReal.ofReal (x e) * v e
def translatedIndex (x : E → ℝ) (v : E → ℝ≥0∞) :=
  ∑ e, if 0 < x e then ENNReal.ofReal (x e) * v e else 0

theorem indices (x : A → E → ℝ) (before after : E → ℕ) (y : E → ℕ → ℝ)
    (h : ∀ e, before e ≤ after e) (k : ℕ) :
    ∀ a, paperIndex (x a) (fun e => paperLine k (roll (before e) (after e) (y e))) =
      translatedIndex (x a) (fun e => translatedLine k (collect (before e) (after e) (y e))) := by
  intro a
  unfold paperIndex translatedIndex
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  dsimp only
  rw [(update before after y h e).1,(lineIndex _ _).1]

theorem unknown (x : E → ℝ) (v : E → ℝ≥0∞) {e : E} (he : 0 < x e) (hu : v e = ⊤) :
    paperIndex x v = ⊤ := by
  apply top_unique
  have h := single_le_sum (f:=fun b => ENNReal.ofReal (x b) * v b)
    (fun _ _ => bot_le) (show e ∈ Finset.univ.filter (fun b => 0 < x b) from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  dsimp only at h
  rw [hu,ENNReal.mul_top (ENNReal.ofReal_pos.mpr he).ne'] at h
  exact h

-- Initial action scores are infinite. Otherwise use every line's
-- cumulative observations as at the close of the preceding episode.
def previous (k : ℕ) (value : A → ℝ≥0∞) (a : A) : ℝ≥0∞ :=
  if k = 0 then ⊤ else value a
theorem choose (k : ℕ) (x : A → E → ℝ) (before after : E → ℕ) (y : E → ℕ → ℝ)
    (h : ∀ e, before e ≤ after e) (a : A) :
    let u := previous k (fun b => paperIndex (x b) (fun e =>
      paperLine k (roll (before e) (after e) (y e))))
    let v := previous k (fun b => translatedIndex (x b) (fun e =>
      translatedLine k (collect (before e) (after e) (y e))))
    (∀ b, u b ≤ u a) ↔ IsGreatest (Set.range v) (v a) := by
  dsimp only
  have he := funext (indices x before after y h k)
  rw [he]
  exact ⟨fun hb => ⟨Set.mem_range_self _,by rintro _ ⟨b,rfl⟩;exact hb b⟩,
    fun hm b => hm.2 (Set.mem_range_self b)⟩

-- The finite record can be all departures through t. This identity is valid
-- for any such record, with arbitrary episode endpoints and any line labels.
theorem fromEvents [Fintype B] (k : ℕ) (x : A → E → ℝ) (line : B → E) (finish : B → ℝ)
    {s t : ℝ} (st : s ≤ t) (y : E → ℕ → ℝ) (a : A) :
    let n := fun e => cumulative line finish e s
    let m := fun e => interval line finish e s t
    let r := fun e => cumulative line finish e t
    let u := previous k (fun b => paperIndex (x b) (fun e =>
      paperLine k (n e + m e, (∑ i ∈ Finset.range (n e), y e i) +
        ∑ i ∈ Finset.range (m e), y e (n e + i))))
    let v := previous k (fun b => translatedIndex (x b) (fun e =>
      translatedLine k (collect (n e) (r e) (y e))))
    (∀ b, u b ≤ u a) ↔ IsGreatest (Set.range v) (v a) := by
  intro n m r u v
  have step (e : E) : n e + m e = r e := completion line finish st e
  have h (e : E) : n e ≤ r e := by rw [←step e]; exact Nat.le_add_right _ _
  have g (e : E) : m e = r e - n e := by rw [←step e,Nat.add_sub_cancel_left]
  have hu : u = previous k (fun b => paperIndex (x b) (fun e =>
      paperLine k (roll (n e) (r e) (y e)))) := by
    simp only [u,roll,g]
  rw [hu]
  exact choose k x n r y h a
end
end Episodes40
#print axioms Episodes40.pathRoute
#print axioms Episodes40.route
#print axioms Episodes40.fcfs
#print axioms Episodes40.completion
#print axioms Episodes40.update
#print axioms Episodes40.lineIndex
#print axioms Episodes40.indices
#print axioms Episodes40.unknown
#print axioms Episodes40.choose
#print axioms Episodes40.rebuild
#print axioms Episodes40.fromEvents
