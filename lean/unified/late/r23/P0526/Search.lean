
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
noncomputable section
namespace Search526
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- events, actions, records, dispatchSets. Fleet and slot types are finite
-- (possibly empty). The declared external rule handles simultaneous events.
inductive Phase where
  | idle | sceneTrip | onScene | hospitalTrip | transfer | returning
inductive Event (I D : Type) where
  | call (j : D)
  | dispatch (i : I) (j : D)
  | reach (i : I) (j : D)
  | leave (i : I)
  | admit (i : I)
  | finish (i : I)
  | base (i : I)
abbrev Point := ℝ × ℝ
structure Vehicle where
  phase : Phase
  origin : Point
  dest : Point
  since : ℝ
structure Call (I : Type) where
  assigned : Option I
  loc : Point
  arrival : ℝ
  priority : ℝ
structure State (I D : Type) where
  time : ℝ
  event : Event I D
  fleet : I → Vehicle
  slot : D → Option (Call I)
variable {I D B : Type}
abbrev Policy (I D B : Type) := State I D → Option B
def actions (π : Policy I D B) :=
  ∀ s, (∃ b, π s = some b) ↔ ∃ i, s.event = Event.finish i
def available (s : State I D) (i : I) :=
  (s.fleet i).phase = Phase.idle ∨ (s.fleet i).phase = Phase.returning
def waiting (s : State I D) (j : D) :=
  ∃ c, s.slot j = some c ∧ c.assigned = none
def priorityFirst (s : State I D) (c : Call I) :=
  ∀ j y, s.slot j = some y → y.assigned = none →
    y.priority < c.priority ∨ (y.priority = c.priority ∧ c.arrival ≤ y.arrival)

def late (T Δ : ℝ) (U : Set ℝ) (s s' : State I D) :=
  s.time ≤ T ∧ ∃ i j c, s'.event = Event.reach i j ∧ s.slot j = some c ∧
    c.assigned = some i ∧ c.priority ∈ U ∧ Δ < s'.time-c.arrival

-- callClock, residual: for a phase that has survived to age a.
def callTail (g : ℝ → ℝ) (t h : ℝ) :=
  Real.exp (-(∫ v in Ioc t (t+h), g v))
def residual (K : Measure ℝ) (a h : ℝ) :=
  (K (Ioi (a+h))).toReal / (K (Ioi a)).toReal

-- race and trajectory on a common primitive sample. none means no further
-- finite candidate. A winning index is ordered by delay, then by Γ priority.
variable {Ω : Type} [MeasurableSpace Ω]
structure Engine (Ω I D B : Type) [MeasurableSpace Ω] where
  P : Measure Ω
  prob : IsProbabilityMeasure P
  alarms : Ω → ℕ → State I D → Option B → Set (ℝ × ℕ)
  win : Ω → ℕ → State I D → Option B → Option (ℝ × ℕ)
  update : Ω → ℕ → State I D → Option B → (ℝ × ℕ) → State I D
def first (A : Set (ℝ × ℕ)) (e : Option (ℝ × ℕ)) : Prop :=
  match e with
  | none => A = ∅
  | some x => x ∈ A ∧ ∀ y ∈ A, x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)
def race (d : Engine Ω I D B) :=
  ∀ w k s x, first (d.alarms w k s x) (d.win w k s x) ∧
    ∀ e, d.win w k s x = some e → 0 ≤ e.1 ∧ (d.update w k s x e).time = s.time+e.1
def advance (d : Engine Ω I D B) (π : Policy I D B) (w : Ω)
    (k : ℕ) (s : Option (State I D)) :=
  s.bind fun u => (d.win w k u (π u)).map (d.update w k u (π u))
def path (d : Engine Ω I D B) (π : Policy I D B) (s : State I D) (w : Ω) :
    ℕ → Option (State I D)
  | 0 => some s
  | k+1 => advance d π w k (path d π s w k)
def weight (α w00 t : ℝ) := if α = 0 then (if t = 0 then w00 else 0) else α ^ t
def charge (α w00 T Δ : ℝ) (U : Set ℝ) (x y : Option (State I D)) : ℝ≥0∞ :=
  match x,y with
  | some s, some t => if late T Δ U s t then ENNReal.ofReal (weight α w00 s.time) else 0
  | _,_ => 0
def expectedLate (d : Engine Ω I D B) (π : Policy I D B) (s : State I D)
    (α w00 T Δ : ℝ) (U : Set ℝ) :=
  ∫⁻ w, ∑' k : ℕ, charge α w00 T Δ U (path d π s w k) (path d π s w (k+1)) ∂d.P

theorem firstUnique (A : Set (ℝ × ℕ)) (a b : Option (ℝ × ℕ))
    (ha : first A a) (hb : first A b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y =>
      change A = ∅ at ha
      have hy : y ∈ A := hb.1
      simp [ha] at hy
  | some x =>
    cases b with
    | none =>
      change A = ∅ at hb
      have hx : x ∈ A := ha.1
      simp [hb] at hx
    | some y =>
      have hx := ha.2 y hb.1
      have hy := hb.2 x ha.1
      have eq : x = y := by
        rcases hx with h|⟨h,e⟩ <;> rcases hy with k|⟨k,f⟩
        · exact False.elim (not_le_of_gt h k.le)
        · exact False.elim (not_le_of_gt h k.le)
        · exact False.elim (not_le_of_gt k h.le)
        · exact Prod.ext h (le_antisymm e f)
      rw [eq]

theorem raceDeterminesCost (d e : Engine Ω I D B) (π : Policy I D B) (s : State I D)
    (α w00 T Δ : ℝ) (U : Set ℝ) (hd : race d) (he : race e) (hp : d.P = e.P)
    (ha : d.alarms = e.alarms) (hu : d.update = e.update) :
    expectedLate d π s α w00 T Δ U = expectedLate e π s α w00 T Δ U := by
  have hw : d.win = e.win := by
    funext w k u x
    apply firstUnique _ _ _ (hd w k u x).1
    rw [ha]
    exact (he w k u x).1
  have ht : path d π s = path e π s := by
    funext w k
    induction k with
    | zero => rfl
    | succ k ih => simp only [path,ih,advance,hw,hu]
  simp only [expectedLate,ht,hp]
#print axioms firstUnique
#print axioms raceDeterminesCost
end Search526
end

noncomputable section
namespace Search526
open MeasureTheory Set Filter
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {I D B : Type} [Fintype B]
def finish (s : State I D) := ∃ i, s.event = Event.finish i
def bits (x : Option B) (b : B) : ℕ := if x = some b then 1 else 0
def validRow (s : State I D) (row : B → ℕ) :=
  (∀ b, row b = 0 ∨ row b = 1) ∧ (∑ b, row b) = if finish s then 1 else 0
def single (s : State I D) (x : Option B) := (∃ b, x = some b) ↔ finish s

theorem oneHot (s : State I D) (x : Option B) :
    validRow s (bits x) ↔ single s x := by
  classical
  have hb : ∀ b, bits x b = 0 ∨ bits x b = 1 := by
    intro b; unfold bits; split <;> simp
  unfold validRow
  rw [and_iff_right hb]
  cases x with
  | none => by_cases h : finish s <;> simp [bits,single,h]
  | some a => by_cases h : finish s <;> simp [bits,single,h]

theorem recover (s : State I D) (row : B → ℕ) (h : validRow s row) :
    ∃! x, single s x ∧ row = bits x := by
  classical
  have hu (x y : Option B) (he : bits x = bits y) : x = y := by
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some b => have := congrFun he b; simp [bits] at this
    | some b =>
      have hh : bits y b = 1 := by rw [←he]; simp [bits]
      by_contra hn
      simp [bits,Ne.symm hn] at hh
  have ex : ∃ x, row = bits x := by
    by_cases hf : finish s
    · have hs : ∑ b, row b = 1 := by rw [h.2,if_pos hf]
      have hne : ∃ b, row b ≠ 0 := by
        by_contra! hz
        simp [hz] at hs
      obtain ⟨a,ha⟩ := hne
      have ha' := (h.1 a).resolve_left ha
      have hz : ∑ b in Finset.univ.erase a, row b = 0 := by
        have e := Finset.sum_erase_add _ row (Finset.mem_univ a)
        rw [hs,ha'] at e
        exact Nat.add_right_cancel (show _ + 1 = 0 + 1 from e)
      refine ⟨some a,funext fun b => ?_⟩
      by_cases he : b = a
      · simp [bits,he,ha']
      · have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (row j))).mp hz b
          (Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩)
        simp [bits,hb,Ne.symm he]
    · have hs : ∑ b, row b = 0 := by rw [h.2,if_neg hf]
      refine ⟨none,funext fun b => ?_⟩
      simpa [bits] using (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (row j))).mp
        hs b (Finset.mem_univ _)
  obtain ⟨x,hx⟩ := ex
  exact ⟨x,⟨(oneHot s x).mp (hx ▸ h),hx⟩,fun y hy => hu y x (hy.2.symm.trans hx)⟩

def dispatch (s : State I D) (loc : I → Point) (dist : Point → Point → ℝ) (i : I) (j : D) :=
  available s i ∧ ∃ c, s.slot j = some c ∧ c.assigned = none ∧ priorityFirst s c ∧
    ∀ m, available s m → dist (loc i) c.loc ≤ dist (loc m) c.loc
theorem noCloser (s : State I D) (loc : I → Point) (dist : Point → Point → ℝ)
    (i : I) (j : D) (h : dispatch s loc dist i j) :
    waiting s j ∧ ∀ c, s.slot j = some c →
    ¬ ∃ m, available s m ∧ dist (loc m) c.loc < dist (loc i) c.loc := by
  obtain ⟨_,c,hc,hw,_,hn⟩ := h
  refine ⟨⟨c,hc,hw⟩,?_⟩
  rintro y hy ⟨m,hm,he⟩
  obtain rfl := Option.some.inj (hy.symm.trans hc)
  exact (hn m hm).not_lt he

theorem startOnly (w00 T Δ : ℝ) (U : Set ℝ) (s s' : State I D) :
    charge 0 w00 T Δ U (some s) (some s') =
      if s.time = 0 ∧ late T Δ U s s' then ENNReal.ofReal w00 else 0 := by
  by_cases ht : s.time = 0 <;> by_cases h : late T Δ U s s' <;> simp [charge,weight,h,ht]
#print axioms oneHot
#print axioms recover
#print axioms noCloser
#print axioms startOnly
end Search526
end