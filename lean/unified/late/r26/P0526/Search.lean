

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
noncomputable section
namespace Search526
open MeasureTheory Set
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {I D B S : Type} [Fintype B] [MeasurableSpace S]
-- S is the actual admissible event space, not every record the programmer
-- could make. Measurability of a finite action is precisely fiber measurability.
abbrev Direct (S B : Type) := S → Option B
abbrev Marked (S B : Type) := S → B → ℕ
def allowed (state : S → State I D) (p : Direct S B) :=
  (∀ s, single (state s) (p s)) ∧ ∀ x, MeasurableSet {s | p s = x}
def allowedBits (state : S → State I D) (q : Marked S B) :=
  (∀ s, validRow (state s) (q s)) ∧ ∀ b, MeasurableSet {s | q s b = 1}
def encode (p : Direct S B) : Marked S B := fun s => bits (p s)
theorem injectiveBits : Function.Injective (@bits B) := by
  intro x y e
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => have h := congrFun e b; simp [bits] at h
  | some a =>
    have h : bits y a = 1 := by rw [← e];simp [bits]
    by_contra hn
    simp [bits,Ne.symm hn] at h

theorem exactlyMeasurable (state : S → State I D) (p : Direct S B) :
    allowed state p ↔ allowedBits state (encode p) := by
  constructor
  · rintro ⟨hv,hm⟩
    refine ⟨fun s => (oneHot _ _).mpr (hv s), fun b => ?_⟩
    simpa [encode,bits] using hm (some b)
  · rintro ⟨hv,hm⟩
    refine ⟨fun s => (oneHot _ _).mp (hv s),?_⟩
    have he (b : B) : MeasurableSet {s | p s = some b} := by simpa [encode,bits] using hm b
    rintro (_|b)
    · have h : {s | p s = none} = (⋃ b : B, {s | p s = some b})ᶜ := by
        ext s; cases h : p s <;> simp [h]
      rw [h]
      exact (MeasurableSet.iUnion he).compl
    · exact he b

theorem decode (state : S → State I D) (q : Marked S B) (h : allowedBits state q) :
    ∃! p, allowed state p ∧ encode p = q := by
  have hw (s : S) := (recover (state s) (q s) (h.1 s)).exists
  choose p hp using hw
  have eq : encode p = q := funext fun s => (hp s).2.symm
  refine ⟨p,⟨(exactlyMeasurable state p).mpr (eq.symm ▸ h),eq⟩,?_⟩
  intro v hv
  exact funext fun s => injectiveBits (congrFun (hv.2.trans eq.symm) s)

-- Keep the entire conditional path law. The event engine may include tied
-- clocks, new calls, returns and the cemetery state. No independence between
-- marks, travel times and service durations is introduced.
variable [MeasurableSpace (Option S)]
abbrev Hist (S : Type) := ℕ → Option S
def stage (state : S → State I D) (α w00 T Δ : ℝ) (U : Set ℝ)
    (w : Hist S) (n : ℕ) := charge α w00 T Δ U ((w n).map state) ((w (n+1)).map state)
def performance (state : S → State I D) (α w00 T Δ : ℝ) (U : Set ℝ)
    (L : Measure (Hist S)) := ∫⁻ w, ∑' n, stage state α w00 T Δ U w n ∂L
def pathLaw (K : S → Option B → Set (Option S) → ℝ≥0∞) (s0 : S)
    (p : Direct S B) (L : Measure (Hist S)) :=
  IsProbabilityMeasure L ∧ (∀ᵐ w ∂L, w 0 = some s0) ∧
  ∀ n : ℕ, ∀ A : Set (Fin (n+1) → Option S), MeasurableSet A →
    ∀ C : Set (Option S), MeasurableSet C →
      L {w | (fun i : Fin (n+1) => w i.val) ∈ A ∧ w (n+1) ∈ C} =
        ∫⁻ w in {w | (fun i : Fin (n+1) => w i.val) ∈ A},
          (match w n with
            | none => if none ∈ C then (1:ℝ≥0∞) else 0
            | some s => K s (p s) C) ∂L
def rowLaw (K : S → Option B → Set (Option S) → ℝ≥0∞) (s0 : S)
    (q : Marked S B) (L : Measure (Hist S)) :=
  IsProbabilityMeasure L ∧ (∀ᵐ w ∂L, w 0 = some s0) ∧
  ∀ n : ℕ, ∀ A : Set (Fin (n+1) → Option S), MeasurableSet A →
    ∀ C : Set (Option S), MeasurableSet C →
      L {w | (fun i : Fin (n+1) => w i.val) ∈ A ∧ w (n+1) ∈ C} =
        ∫⁻ w in {w | (fun i : Fin (n+1) => w i.val) ∈ A},
          (match w n with
            | none => if none ∈ C then (1:ℝ≥0∞) else 0
            | some s => K s (Function.invFun (@bits B) (q s)) C) ∂L

theorem sameLaw (K : S → Option B → Set (Option S) → ℝ≥0∞) (s0 : S)
    (p : Direct S B) (L : Measure (Hist S)) :
    rowLaw K s0 (encode p) L ↔ pathLaw K s0 p L := by
  have e (a : Option B) : Function.invFun (@bits B) (bits a) = a :=
    Function.leftInverse_invFun injectiveBits _
  simp only [rowLaw,pathLaw,encode,e]

theorem allDispatches (state : S → State I D)
    (K : S → Option B → Set (Option S) → ℝ≥0∞) (s0 : S)
    (α w00 T Δ : ℝ) (U : Set ℝ) (L : Measure (Hist S)) (v : ℝ≥0∞) :
    (∃ p, allowed state p ∧ pathLaw K s0 p L ∧ performance state α w00 T Δ U L = v) ↔
    (∃ q, allowedBits state q ∧ rowLaw K s0 q L ∧ performance state α w00 T Δ U L = v) := by
  constructor
  · rintro ⟨p,h,g,e⟩
    exact ⟨encode p,(exactlyMeasurable _ _).mp h,(sameLaw _ _ _ _).mpr g,e⟩
  · rintro ⟨q,h,g,e⟩
    obtain ⟨p,⟨hp,rfl⟩,_⟩ := decode state q h
    exact ⟨p,hp,(sameLaw _ _ _ _).mp g,e⟩
#print axioms injectiveBits
#print axioms exactlyMeasurable
#print axioms decode
#print axioms sameLaw
#print axioms allDispatches
end Search526
end
noncomputable section
namespace Search526
open MeasureTheory Set Filter
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {I D B S E : Type} [Fintype B] [MeasurableSpace S] [MeasurableSpace (Option S)]
  [MeasurableSpace E]
-- Realize the event kernel from all marks and competing clocks together.
-- In particular no independence of residual service and travel is imposed.
def kernel26 (M : S → Option B → Measure E)
    (next : S → Option B → E → Option S) (s : S) (a : Option B) (C : Set (Option S)) :=
  M s a {e | next s a e ∈ C}
theorem race26 (state : S → State I D) (q : Marked S B) (h : allowedBits state q) :
    ∃! p, allowed state p ∧ encode p = q ∧
      ∀ (s : S) (M : S → Option B → Measure E) (f : S → Option B → E → Option S)
        (C : Set (Option S)),
        kernel26 M f s (p s) C =
         M s (Function.invFun (@bits B) (q s))
           {e | f s (Function.invFun (@bits B) (q s)) e ∈ C} := by
  obtain ⟨p,⟨hp,rfl⟩,hu⟩ := decode state q h
  refine ⟨p,⟨hp,rfl,?_⟩,fun a ha => hu a ⟨ha.1,ha.2.1⟩⟩
  intro s M f C
  have h1 : Function.invFun (@bits B) (bits (p s)) = p s :=
    Function.leftInverse_invFun injectiveBits _
  simp only [kernel26,encode,h1]

-- One and the same state rule is used for every initial condition, event law,
-- horizon and cost parameter. This is stronger than equal optima per scenario.
theorem uniform26 (state : S → State I D) (p : Direct S B) (h : allowed state p) :
    allowedBits state (encode p) ∧
    ∀ (M : S → Option B → Measure E) (f : S → Option B → E → Option S)
      (s : S) (α w T Δ : ℝ) (U : Set ℝ),
      {z : Measure (Hist S) × ℝ≥0∞ | pathLaw (kernel26 M f) s p z.1 ∧
         performance state α w T Δ U z.1 = z.2} =
      {z : Measure (Hist S) × ℝ≥0∞ | rowLaw (kernel26 M f) s (encode p) z.1 ∧
         performance state α w T Δ U z.1 = z.2} := by
  refine ⟨(exactlyMeasurable state p).mp h,?_⟩
  intro M f s α w T Δ U
  ext z
  simp only [mem_setOf_eq,sameLaw]
-- Survival update on the information event D > a.
theorem residual26 (S : ℝ → ℝ) (a u : ℝ) (ha : 0 < S a)
    (r : ℝ) : S a * r = S (a+u) ↔ r = S (a+u)/S a := by
  rw [eq_div_iff ha.ne',mul_comm]
#print axioms race26
#print axioms uniform26
#print axioms residual26
end Search526
end