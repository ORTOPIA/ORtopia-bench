namespace Effective
open ModelJudge
variable {I P : Type} {a b : Model I P ℝ}

/-- Use one order for both minimization and maximization. -/
def cost (a : Model I P ℝ) (d : I) (x : a.Raw d) : ℝ :=
  match a.sense with
  | .min => a.value d x
  | .max => -a.value d x

/-- Private slack may be tightened separately in each direction. -/
def Transfer (domain : I → Prop) (a b : Model I P ℝ) : Prop :=
  ∀ d, domain d → ∀ x, a.feasible d x →
    ∃ y, b.feasible d y ∧ b.observe d y = a.observe d x ∧ cost b d y ≤ cost a d x

def Equivalent (a b : Model I P ℝ) : Prop :=
  Transfer a.accepts a b ∧ Transfer a.accepts b a

def Best (a : Model I P ℝ) (d : I) (x : a.Raw d) : Prop :=
  a.feasible d x ∧ ∀ z, a.feasible d z → cost a d x ≤ cost a d z

theorem recover {domain : I → Prop} (f : Transfer domain a b) (g : Transfer domain b a)
    (d : I) (hd : domain d) (x : a.Raw d) (hx : Best a d x) :
    ∃ y, Best b d y ∧ b.observe d y = a.observe d x ∧ cost b d y = cost a d x := by
  obtain ⟨y,hy,obs,upper⟩ := f d hd x hx.1
  have lower : ∀ z, b.feasible d z → cost a d x ≤ cost b d z := by
    intro z hz
    obtain ⟨w,hw,_,h⟩ := g d hd z hz
    exact le_trans (hx.2 _ hw) h
  exact ⟨y, ⟨hy,fun z hz => le_trans upper (lower z hz)⟩,obs,le_antisymm upper (lower y hy)⟩

/-- This statement does not assume attainment, compactness or boundedness. -/
theorem thresholds (h : Equivalent a b) (d : I) (hd : a.accepts d) (plan : P) (t : ℝ) :
    (∃ x, a.feasible d x ∧ a.observe d x = plan ∧ cost a d x ≤ t) ↔
    (∃ y, b.feasible d y ∧ b.observe d y = plan ∧ cost b d y ≤ t) := by
  constructor
  · rintro ⟨x,hx,obs,c⟩
    obtain ⟨y,hy,q,s⟩ := h.1 d hd x hx
    exact ⟨y,hy,q.trans obs,le_trans s c⟩
  · rintro ⟨y,hy,obs,c⟩
    obtain ⟨x,hx,q,s⟩ := h.2 d hd y hy
    exact ⟨x,hx,q.trans obs,le_trans s c⟩

def UniqueCost (domain : I → Prop) (a : Model I P ℝ) : Prop :=
  ∀ d, domain d → ∀ x y, a.feasible d x → a.feasible d y →
    a.observe d x = a.observe d y → cost a d x = cost a d y

theorem exactTransfer {domain : I → Prop}
    (sense : a.sense = b.sense) (single : UniqueCost domain a)
    (f : Transfer domain a b) (g : Transfer domain b a) :
    PlanGraph.TransfersOn domain a b := by
  intro d hd x hx
  obtain ⟨y,hy,q,s⟩ := f d hd x hx
  obtain ⟨z,hz,q',s'⟩ := g d hd y hy
  have eq := single d hd z x hz hx (q'.trans q)
  have val := le_antisymm s (eq ▸ s' : cost a d x ≤ cost b d y)
  refine ⟨y,hy,q,?_⟩
  unfold cost at val
  rw [sense] at val
  cases hb : b.sense <;> simpa only [hb, neg_inj] using val

/-- When each observable determines a value in each model and the senses
    agree, a strict separating example also separates their attainable cuts.
    This conclusion is confined to this domain and this observation map. -/
theorem rigid (sense : a.sense = b.sense)
    (u : UniqueCost a.accepts a) (v : UniqueCost a.accepts b)
    (h : Equivalent a b) : PlanGraph.Equivalent a b :=
  PlanGraph.equivalentOfTransfers sense
    (exactTransfer sense u h.1 h.2) (exactTransfer sense.symm v h.2 h.1)
end Effective

