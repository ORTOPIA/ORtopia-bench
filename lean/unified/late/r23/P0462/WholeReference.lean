import AllocationVariants
namespace WholeReference
abbrev Parameter := Nat
abbrev Input := AllocationVariants.Input
abbrev Plan := AllocationVariants.Plan
abbrev Value (_ : Parameter) := ℝ
noncomputable def model := AllocationVariants.model .divisible
noncomputable def integerModel := AllocationVariants.model .wholeUnits
end WholeReference
