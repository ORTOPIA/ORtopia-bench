namespace WorkStart
/-- Single random start, no scheduled switches. A history records the
    two elapsed times, the phase (including the start itself), and the
    number of subsequent rewarded arrivals. Enough for all state terms
    and integrals evaluated by this contract. -/
inductive Phase where
  | waiting | starting | working
  deriving DecidableEq
structure Hist where
  phase : Phase
  idle : ℝ
  active : ℝ
  hits : Nat
  jump : Bool
  hi : 0 ≤ idle
  ha : 0 ≤ active

def zero : Hist := ⟨.waiting,0,0,0,false,le_rfl,le_rfl⟩
def start : Hist := ⟨.starting,1,0,0,false,by norm_num,le_rfl⟩
def work : Hist := ⟨.working,1,1,0,false,by norm_num,by norm_num⟩
def pre (h : Hist) := h.phase = Phase.working
def post (h : Hist) := h.phase ≠ Phase.waiting
def gain (h : Hist) : ℝ := if pre h then 1 else 0
def hazard (h : Hist) : ℝ := if pre h then 0 else 1
def flow (h : Hist) : ℝ := if post h then 1 else 2
def pay (h : Hist) : ℝ := 2*h.idle + h.active + h.hits
def lump (h : Hist) : ℝ := if h.jump then gain h else 0

/-- For a switch at T and unit discount, exposure is exp(-T).
    The discounted count of rewarded arrivals is Z. Linearity and the
    Poisson compensator give E Z = 2 E exposure at compliance.
    The same calculation for any effort uses intensity 1 + effort. -/
structure Counts (Ω : Type) where
  exposure : Ω → ℝ
  bonuses : Ω → ℝ
  earlier : Ω → ℝ
  mean : (Ω → ℝ) → ℝ
  const : ∀ a, mean (fun _ => a) = a
  centered : mean (fun w => 2 - exposure w + bonuses w - exposure w) =
    2 - mean exposure + mean bonuses - mean exposure
  compensation : mean bonuses = 2 * mean exposure

theorem deviation (exposure effort bonus : ℝ) (comp : bonus = exposure + effort) :
    2 - exposure + bonus - effort = 2 := by linarith
theorem indifferent (u v a b c : ℝ) (hu : a = c+u) (hv : b = c+v) :
    2 - c + a - u = 2 - c + b - v := by
  rw [deviation c u a hu, deviation c v b hv]

def p (Ω : Type) : GParam := ⟨Hist, Ω⟩
def plan (Ω : Type) : GPlan (p Ω) := ⟨pay, fun _ => 0, hazard⟩
/-- Summary-clock implementation for the public input primitives on this
    contract. Time-integrands here are phase-constant. Arrival-integrands
    here vanish before the start. Other inputs are not used by the witness.
    This is a proof about the public contract graph, not a formal
    construction of a filtered Poisson space. -/
def data {Ω : Type} (m : Counts Ω) : GInput (p Ω) where
  mu := 2
  baseRate := 1
  revenue := 3
  effort := 1
  operating := 1
  setup := 1
  rate := 1
  rho := 1
  cap := 100
  predictable := fun f => ∀ h k, (pre h ↔ pre k) → f h = f k
  integrableRate := fun f => ∀ h, 0 ≤ f h ∧ f h ≤ 1
  counting := fun f => ∀ h k, h.idle ≤ k.idle → h.active ≤ k.active → h.hits ≤ k.hits → f h ≤ f k
  paymentProcess := fun f => ∀ h k, h.idle ≤ k.idle → h.active ≤ k.active → h.hits ≤ k.hits → f h ≤ f k
  flow := fun _ => flow
  impulse := fun _ => lump
  initial := fun _ => zero
  before := fun _ _ => pre
  after := fun _ _ => post
  switches := fun a _ h => a h + (if post h then 1 else 0)
  priorPromise := fun _ _ _ _ => 2
  promise := fun _ _ _ _ => 2
  arrivalGain := fun _ _ _ => gain
  switchLoss := fun _ _ _ _ => 0
  timeIntegral := fun f h => h.idle * f zero + h.active * f work
  arrivalIntegral := fun f h => (h.hits:ℝ) * f work
  switchIntegral := fun f h => if post h then f start else 0
  discountedCount := fun _ w => m.earlier w + m.bonuses w
  discountedPayments := fun _ _ w => 2 - m.exposure w + m.bonuses w
  discountedTime := fun _ f w => (1-m.exposure w)*f zero + m.exposure w*f work
  discountedChanges := fun _ f w => m.exposure w * f start
  expect := fun _ _ => m.mean

theorem accept {Ω : Type} (m : Counts Ω) : (gold (p Ω)).accepts (data m) := by
  norm_num [gold,WholeReference.model,data]

theorem payMono (h k : Hist) (hi : h.idle ≤ k.idle) (ha : h.active ≤ k.active)
    (hn : h.hits ≤ k.hits) : pay h ≤ pay k := by
  have le : (h.hits:ℝ) ≤ k.hits := Nat.cast_le.mpr hn
  unfold pay
  linarith

theorem admit {Ω : Type} [Nonempty Ω] (m : Counts Ω) :
    (submitted (p Ω)).feasible (data m) (plan Ω) := by
  simp only [submitted,data,plan]
  refine ⟨⟨payMono,?_,?_,?_,?_⟩,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intros; exact le_rfl
  · intro h k hk
    simp only [hazard,hk]
  · intro h
    unfold hazard
    split <;> norm_num
  · intro h
    unfold hazard
    split <;> norm_num
  · intro h
    by_cases e : post h
    · exact ⟨Nat.zero_le _,fun _ => ⟨0,by simp [e]⟩,fun _ => e⟩
    · simp only [if_neg e]
      exact ⟨Nat.zero_le _,fun h' => (e h').elim,by rintro ⟨k,hk⟩; omega⟩
  · intro h
    refine ⟨?_,?_,?_⟩
    · unfold lump gain
      split_ifs <;> norm_num
    · unfold flow
      split_ifs <;> norm_num
    · unfold pay
      exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) h.hi) h.ha) (Nat.cast_nonneg _)
  · have center := m.centered
    rw [m.compensation] at center
    simp [lump,zero,post,work,m.const]
    exact (m.const 2).trans (center.trans (by ring)).symm
  · intro h k hk
    simp only [gain,hk]
  · intros; trivial
  · intro h
    refine ⟨Classical.choice (inferInstance : Nonempty Ω),?_⟩
    simp [pay,zero,gain,pre,work]
    ring
  · intro h
    norm_num [lump,zero]
    have h₀ : (0:ℝ) ≤ 2 ∧ (2:ℝ) ≤ 100 := by norm_num
    exact ⟨h₀.1.trans_eq (m.const 2).symm, (m.const 2).trans_le h₀.2⟩
  · intro h _
    unfold gain
    split <;> norm_num
  · intro h he
    norm_num [gain,he]

/-- The current-state local constraint alone forbids this plan. -/
theorem failIC {Ω : Type} (m : Counts Ω) :
    ¬ (gold (p Ω)).feasible (data m) (plan Ω) := by
  intro h
  have ic := h.2.2.2.2.2.2.2.2.1 start
  norm_num [data,plan,post,pre,gain,start] at ic

theorem separated {Ω : Type} [Nonempty Ω] (m : Counts Ω) :
    PlanGraph.Reachable (submitted (p Ω)) (data m) (plan Ω) ((submitted (p Ω)).value (data m) (plan Ω)) ∧
    ∀ v, ¬ PlanGraph.Reachable (gold (p Ω)) (data m) (plan Ω) v := by
  refine ⟨⟨_,admit m,rfl,rfl⟩,?_⟩
  rintro v ⟨x,hx,hp,_⟩
  change x = plan Ω at hp
  rw [hp] at hx
  exact failIC m hx

/-- A one-point representation of the first moments alone. With
    unit exponential switch intensity E exp(-T)=1/2. No assertion is
    made that the full Poisson law has only one outcome. -/
def moments : Counts Unit where
  exposure := fun _ => 1/2
  bonuses := fun _ => 1
  earlier := fun _ => 1/2
  mean := fun f => f ()
  const := fun _ => rfl
  centered := rfl
  compensation := by norm_num
end WorkStart

theorem effective :
    (¬ ∀ p : GParam, PlanGraph.Equivalent (gold p) (submitted p)) ∧
    (∀ (Ω : Type) [Nonempty Ω] (m : WorkStart.Counts Ω), (gold (WorkStart.p Ω)).accepts (WorkStart.data m) ∧
      (submitted (WorkStart.p Ω)).feasible (WorkStart.data m) (WorkStart.plan Ω) ∧
      ∀ v, ¬ PlanGraph.Reachable (gold (WorkStart.p Ω)) (WorkStart.data m) (WorkStart.plan Ω) v) ∧
    ∀ u v a b c : ℝ, a = c+u → b = c+v → 2-c+a-u = 2-c+b-v := by
  refine ⟨?_,fun Ω _ m => ⟨WorkStart.accept m,WorkStart.admit m,(WorkStart.separated m).2⟩,
    WorkStart.indifferent⟩
  intro eq
  have h := (eq (WorkStart.p Unit)).2 _ (WorkStart.accept WorkStart.moments) (WorkStart.plan Unit)
    ((submitted (WorkStart.p Unit)).value (WorkStart.data WorkStart.moments) (WorkStart.plan Unit))
  exact (WorkStart.separated WorkStart.moments).2 _ (h.mpr (WorkStart.separated WorkStart.moments).1)
end
#print axioms effective
