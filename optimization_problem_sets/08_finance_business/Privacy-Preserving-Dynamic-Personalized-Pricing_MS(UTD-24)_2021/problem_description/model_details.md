# Privacy-aware personalized pricing

A retailer sells one product with unlimited inventory. For each customer, it observes personal information, quotes a price between zero and one, and then observes demand. Later quotes can reveal information about earlier purchases. The retailer therefore learns from private summaries of completed transactions. Its business objective is expected cumulative revenue. To evaluate its pricing policy, we compare what it earns with what a seller who knows demand could earn under the same pricing restrictions and under unrestricted pricing.

The selected implementation follows the timing in §6.1. One covariance tree serves the entire horizon. After customer j, for 1 ≤ j < T, it incorporates that customer's feature and releases a noisy sum through row j. The first adaptive quote uses the release from the last exploration customer. Every later quote uses the preceding release, including the final quote, which uses R_(T−1). The retailer then records the final purchase and the transaction sequence ends.

The sequence of customer contexts is fixed before pricing begins. Every opening exploration quote must be uniform. Subsequently, a strict covariance-doubling test and a cap on calls govern when the retailer refits demand to all earlier observations. The fit uses a Gaussian linear perturbation and a radius-two constraint. When several prices maximize the capped score, select the largest.

Regret is the expected revenue of a fully informed seller free to choose prices less the expected revenue of the specified policy. Predictable revenue is the sum of quoted prices times the corresponding conditional mean demands. Privacy of future public prices is assessed on neighboring records with the same sequence of exploration prices.
