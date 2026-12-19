namespace GasExpanded

structure Raw (p : Parameter) where
  plan : Plan p
  flowAbs : Fin p.arcs → ℝ
  flowProduct : Fin p.arcs → ℝ
  pressureDiff : Fin p.arcs → ℝ
  pressureAbs : Fin p.arcs → ℝ
  pressureProduct : Fin p.arcs → ℝ

def delta {p : Parameter} (d : Input p) (x : Plan p) (a : Fin p.arcs) :=
  x.pressure (d.tail a) - x.pressure (d.head a)

def form {p : Parameter} (d : Input p) (y : Raw p) : Prop :=
  (∀ i, d.pressureLo i ≤ y.plan.pressure i ∧ y.plan.pressure i ≤ d.pressureHi i) ∧
  (∀ i, if d.kind i = .internal then y.plan.nomination i = 0 else
    d.nominationLo i ≤ y.plan.nomination i ∧ y.plan.nomination i ≤ d.nominationHi i) ∧
  (∀ i, (∑ a, if d.tail a = i then y.plan.flow a else 0) -
    (∑ a, if d.head a = i then y.plan.flow a else 0) = y.plan.nomination i) ∧
  (∀ a, d.flowLo a ≤ y.plan.flow a ∧ y.plan.flow a ≤ d.flowHi a) ∧
  (∀ a, d.pipe a = true ∨ d.resistor a = true →
    y.flowAbs a = |y.plan.flow a| ∧ y.flowProduct a = y.flowAbs a * y.plan.flow a ∧ 0 ≤ y.flowAbs a) ∧
  (∀ a, d.pipe a = true → (y.plan.pressure (d.head a))^2 =
    d.pipePressureCoef a * (y.plan.pressure (d.tail a))^2 - d.pipeFlowCoef a * y.flowProduct a) ∧
  (∀ a, d.resistor a = true → y.pressureDiff a = delta d y.plan a ∧
    y.pressureAbs a = |y.pressureDiff a| ∧ y.pressureProduct a = y.pressureAbs a * y.pressureDiff a ∧
    0 ≤ y.pressureAbs a ∧ (y.plan.pressure (d.tail a))^2 - (y.plan.pressure (d.head a))^2 + y.pressureProduct a =
    2 * d.resistorCoef a * y.flowProduct a)

def expanded (p : Parameter) : Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Raw p
  accepts := fun _ => True
  feasible := form
  observe := fun _ y => y.plan
  value := fun d y => ∑ i, d.component i y.plan
  sense := .min

def lift {p : Parameter} (d : Input p) (x : Plan p) : Raw p :=
  ⟨x, fun a => |x.flow a|, fun a => signedSquare (x.flow a), delta d x,
    fun a => |delta d x a|, fun a => signedSquare (delta d x a)⟩

theorem bridge (p : Parameter) : Reformulation.Obligations (WholeReference.model p) (expanded p) := by
  refine ⟨rfl, fun _ => Iff.rfl, ?_, ?_⟩
  · intro d _ x hx
    obtain ⟨press,nom,balance,flow,pipe,res⟩ := hx
    refine ⟨lift d x, ?_, rfl, rfl⟩
    exact ⟨press,nom,balance,flow, fun a _ => ⟨rfl,rfl,abs_nonneg _⟩, pipe,
      fun a ha => ⟨rfl,rfl,rfl,abs_nonneg _,res a ha⟩⟩
  · intro d _ y hy
    obtain ⟨press,nom,balance,flow,joint,pipe,res⟩ := hy
    refine ⟨y.plan, ⟨press,nom,balance,flow,?_,?_⟩, rfl,rfl⟩
    · intro a ha
      obtain ⟨mag,prod,_⟩ := joint a (Or.inl ha)
      simpa only [prod,mag,signedSquare] using pipe a ha
    · intro a ha
      obtain ⟨mag,prod,_⟩ := joint a (Or.inr ha)
      obtain ⟨diff,absDiff,pDiff,_,phys⟩ := res a ha
      simpa only [prod,mag,pDiff,absDiff,diff,delta,signedSquare] using phys

end GasExpanded
