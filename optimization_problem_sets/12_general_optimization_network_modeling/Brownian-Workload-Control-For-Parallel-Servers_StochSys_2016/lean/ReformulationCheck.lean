import Init

namespace ReformulationCheck

/- Full and reduced workload controls live on the SAME filtered Brownian
space. The comparison is conditional on two admissible cone decompositions.
With the same workload path almost surely, discounted holding cost agrees. -/
structure Workload (Ω T W V : Type) where
  brownianInput : Ω → T → W
  addDisplacement : W → W → W
  inWorkloadCone : W → Prop
  ae : (Ω → Prop) → Prop
  aeTrue : ∀ p, (∀ o, p o) → ae p
  aeMono : ∀ p q, ae p → (∀ o, p o → q o) → ae q
  aeAnd : ∀ p q, ae p → ae q → ae (fun o => p o ∧ q o)
  cost : (Ω → T → W) → V
  adaptedWorkload : (Ω → T → W) → Prop
  cadlagWorkload : (Ω → T → W) → Prop
  costCongr : ∀ x y, ae (fun o => ∀ t, x o t = y o t) → cost x = cost y

structure Controls (Ω T W U : Type) where
  displacement : U → Ω → T → W
  adapted : U → Prop
  cadlag : U → Prop
  initialAndMonotone : U → Ω → Prop

variable {Ω T W V U Z : Type}

def workloadPath (d : Workload Ω T W V) (m : Controls Ω T W U) (u : U) (o t) :=
  d.addDisplacement (d.brownianInput o t) (m.displacement u o t)

def feasible (d : Workload Ω T W V) (m : Controls Ω T W U) (u : U) : Prop :=
  m.adapted u ∧ m.cadlag u ∧ d.ae (fun o => m.initialAndMonotone u o) ∧
  d.ae (fun o => ∀ t, d.inWorkloadCone (workloadPath d m u o t))

/-- A direction of the cone representation: apply nonnegative column
coefficients to a control, preserving its path properties and displacement.
No optimality or equality of feasible-value sets is assumed here. -/
structure ColumnMap (d : Workload Ω T W V) (m : Controls Ω T W U) (n : Controls Ω T W Z) where
  transform : U → Z
  preservesAdapted : ∀ u, m.adapted u → n.adapted (transform u)
  preservesCadlag : ∀ u, m.cadlag u → n.cadlag (transform u)
  preservesMonotone : ∀ u o, m.initialAndMonotone u o → n.initialAndMonotone (transform u) o
  columns : ∀ u o t, m.displacement u o t = n.displacement (transform u) o t

theorem transport (d : Workload Ω T W V) (m : Controls Ω T W U) (n : Controls Ω T W Z)
    (f : ColumnMap d m n) (u : U) (hu : feasible d m u) :
    feasible d n (f.transform u) ∧
    d.cost (workloadPath d m u) = d.cost (workloadPath d n (f.transform u)) := by
  have eqPath : ∀ o t, workloadPath d m u o t = workloadPath d n (f.transform u) o t :=
    fun o t => congrArg (d.addDisplacement (d.brownianInput o t)) (f.columns u o t)
  obtain ⟨ha,hc,hm,hw⟩ := hu
  refine ⟨⟨f.preservesAdapted u ha, f.preservesCadlag u hc,
    d.aeMono _ _ hm (f.preservesMonotone u), d.aeMono _ _ hw ?_⟩,
    d.costCongr _ _ (d.aeTrue _ eqPath)⟩
  intro o hp t
  rw [← eqPath o t]
  exact hp t

theorem coneEquivalent (d : Workload Ω T W V) (full : Controls Ω T W U) (reduced : Controls Ω T W Z)
    (forward : ColumnMap d full reduced) (backward : ColumnMap d reduced full) (v : V) :
    (∃ u, feasible d full u ∧ d.cost (workloadPath d full u) = v) ↔
    (∃ z, feasible d reduced z ∧ d.cost (workloadPath d reduced z) = v) := by
  constructor
  · rintro ⟨u, hu, hv⟩
    obtain ⟨hz, he⟩ := transport d full reduced forward u hu
    exact ⟨forward.transform u, hz, he.symm.trans hv⟩
  · rintro ⟨z, hz, hv⟩
    obtain ⟨hu, he⟩ := transport d reduced full backward z hz
    exact ⟨backward.transform z, hu, he.symm.trans hv⟩

/-- Eliminate the explicit workload process W in the reduced model (4.7).
The balance is required simultaneously at every time almost surely.
The same value statement holds on each filtered input space. -/
theorem equivalent (d : Workload Ω T W V) (m : Controls Ω T W U) (u : U) (v : V)
    (adaptedSum : m.adapted u → d.adaptedWorkload (workloadPath d m u))
    (cadlagSum : m.cadlag u → d.cadlagWorkload (workloadPath d m u)) :
    (∃ w : Ω → T → W, d.adaptedWorkload w ∧ d.cadlagWorkload w ∧
       m.adapted u ∧ m.cadlag u ∧
       d.ae (fun o => m.initialAndMonotone u o) ∧
       d.ae (fun o => ∀ t, w o t = workloadPath d m u o t) ∧
       d.ae (fun o => ∀ t, d.inWorkloadCone (w o t)) ∧ d.cost w = v) ↔
    (feasible d m u ∧ d.cost (workloadPath d m u) = v) := by
  constructor
  · rintro ⟨w, _, _, ha, hc, hm, balance, hw, hv⟩
    refine ⟨⟨ha, hc, hm, d.aeMono _ _ (d.aeAnd _ _ balance hw) ?_⟩,
      (d.costCongr _ _ balance).symm.trans hv⟩
    intro o hs t
    rw [← hs.1 t]
    exact hs.2 t
  · rintro ⟨⟨ha, hc, hm, hw⟩, hv⟩
    exact ⟨workloadPath d m u, adaptedSum ha, cadlagSum hc, ha, hc, hm,
      d.aeTrue _ (fun _ _ => rfl), hw, hv⟩

end ReformulationCheck

