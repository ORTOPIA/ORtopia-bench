# Robust Portfolio Selection from Paired Historical Information

A portfolio manager uses a finite, nonempty collection of historical observations. Each observation's side information and asset returns remain paired. The current side information is given. The dimensions of the side information vector and the asset return vector are both positive integers. The allocation vector belongs to the supplied permissible allocation set, and the supporting return level belongs to the supplied permissible range.

The transport-radius coefficient, conditioning coefficient and return-tradeoff coefficient are given real numbers. The shared transport weight is nonnegative and the shared adjustment can be any real number. Each sample has a nonnegative assessment and a nonnegative linking amount. The shared proportion lies between zero and one inclusive. Allocation and sampled-return vectors have matching lengths.

For the complete allocation, double every allocation component and append one minus shared proportion minus conditioning coefficient times transport weight. Square these entries, add them and take the square root. The result cannot exceed one minus shared proportion plus conditioning coefficient times transport weight.

Each sample linking amount is the sum of five contributions: conditioning coefficient times sample assessment, conditioning coefficient times the sum of squared coordinate differences between current and sampled information times transport weight, conditioning coefficient times shared adjustment, one quarter of the square of return-tradeoff coefficient, and that tradeoff coefficient times supporting return level.

For each sample, double the sum of the products of asset returns and their corresponding allocation components. Subtract twice the supporting return level and then subtract the tradeoff coefficient. Add the square of that result to the square of the difference between the sample’s linking amount and the shared proportion, then take the square root of the sum. The square root cannot exceed the sum of the sample’s linking amount and the shared proportion.

The manager seeks the infimum of the total assessment over the feasible allocations and auxiliary decisions. The total assessment is the sum of the transport-radius coefficient times the transport weight, the conditioning coefficient times the shared adjustment, and the arithmetic mean of the sample assessments.
