import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace PurchaseSubsidyBoundary

/-- Once sales saturate, increasing the offered quantity by one unit
strictly improves the firm's profit if the subsidy exceeds marginal cost. -/
theorem fullCoverageCannotMaximize
    (cost subsidy price supportBound : ℝ) (sales : ℝ → ℝ)
    (profit : ℝ → ℝ) (aboveCost : cost < subsidy)
    (saturated : sales (supportBound + 1) = sales supportBound)
    (accounting : ∀ q, profit q = price * sales q - cost * q + subsidy * q) :
    profit supportBound < profit (supportBound + 1) := by
  rw [accounting supportBound, accounting (supportBound + 1), saturated]
  linarith

end PurchaseSubsidyBoundary
