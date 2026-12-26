import WholeReference
open WholeReference MeasureTheory
open scoped BigOperators
noncomputable section
open Classical
variable {p : Parameter}
def candidateFlow (d : Input p) (π : Plan p) (ω : p.Shock) : Nat → State p
  | 0 => d.initial
  | n+1 =>
    let s := candidateFlow d π ω n
    let t := n*d.delta
    let z := (π t s).replacement
    let h := fun i => ∑ m, z m i
    { delay := fun i => (1-h i)*(d.scheduled (t+d.delta) i-d.reached t s ω i)
      passengers := fun i => (1-h i)*d.occupancy t s ω i + h i*d.countAfter t s ω i
      location := fun m => ∑ i, z m i*d.reached t s ω i
      left := fun m => (∑ i, z m i*(d.length/(2*d.speed)+d.alight*d.occupancy t s ω i)) +
        (1-∑ i, z m i)*max (s.left m-d.delta) 0 }
def submittedStep (d : Input p) (π : Plan p) (t : Nat) (ω : p.Shock) : ℝ :=
  let s := candidateFlow d π ω
  let a := fun j => π (j*d.delta) (s j)
  let u := s (t/d.delta)
  ∑ i, (d.activeIntegral t s a ω i + if t % d.delta = 0 then
    ∑ m, (a (t/d.delta)).replacement m i * (d.rate*travel d t u m i +
      d.rate*(d.length/(2*d.speed)+d.alight*d.occupancy t u ω i) + d.retiredIntegral t u ω m i) else 0)
def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := valid
  feasible := fun d π =>
    letI := d.ms
    ∀ᵐ ω ∂d.law, ∀ n : Nat, let s := candidateFlow d π ω n; eligible d (n*d.delta) s (π (n*d.delta) s)
  observe := fun _ π => π
  value := fun d π =>
    letI := d.ms
    total (fun t => if Integrable (submittedStep d π t) d.law
      then some (∫ ω, submittedStep d π t ω ∂d.law) else none)
  sense := .min
end
