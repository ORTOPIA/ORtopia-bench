namespace MetricGap
open WholeReference
noncomputable section
variable {p : Parameter}
structure Lengths where
  first : ℝ
  second : ℝ
  firstPos : 0 < first
  secondPos : 0 < second

def Lengths.metric (a : Lengths) := mat (1/a.first^2) (1/a.second^2) 0
def representable (d : Input p) : Prop := ∃ a : Lengths, d.metricInverse = a.metric
def axisValue (d : Input p) (a : Lengths) (x y : Features) :=
  d.kernelScale * exponential (-((x 0-y 0)^2/a.first^2+(x 1-y 1)^2/a.second^2)/2)

theorem axisAllSamples (d : Input p) (a : Lengths) (h : d.metricInverse = a.metric)
    (x y : Features) : kernel d x y = axisValue d a x y := by
  unfold kernel axisValue
  rw [h]
  congr 2
  norm_num [Lengths.metric,mat,Fin.sum_univ_two,div_eq_mul_inv]
  ring

theorem diagonalOnly (d : Input p) (h : representable d) :
    d.metricInverse 0 1 = 0 ∧ d.metricInverse 1 0 = 0 := by
  obtain ⟨a,r⟩ := h
  rw [r]
  norm_num [Lengths.metric,mat]

theorem fullMetricOutside : ¬ representable (dat 2 2 1) := by
  intro e
  have q := (diagonalOnly _ e).1
  change mat 2 2 1 0 1 = 0 at q
  norm_num [mat] at q
end
end MetricGap
#print axioms MetricGap.axisAllSamples
#print axioms MetricGap.diagonalOnly
#print axioms MetricGap.fullMetricOutside
