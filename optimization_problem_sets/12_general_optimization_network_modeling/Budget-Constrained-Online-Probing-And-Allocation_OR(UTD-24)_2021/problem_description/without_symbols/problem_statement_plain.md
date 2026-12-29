# Online acceptance and probing with two budgets

## Decisions and observations

One item arrives each period. Observe its public type and either reject it, accept it immediately or probe it. A probe reveals the reward subtype before the acceptance decision. Rejecting yields zero. Each probe consumes one probe unit, even on rejection. Each acceptance consumes one acceptance unit and earns the realized reward. Neither remaining budget may become negative.

Count time by periods remaining. The instance gives the initial budgets and the distribution of public types. Given the public types, draw the hidden subtypes independently from their conditional distributions. The mean reward of a type is its probability-weighted subtype reward.

## Small and medium instances

Maximize expected total reward over the input distribution. Specify the first action for each reachable combination of periods remaining, remaining budgets and current public type. After a probe, specify acceptance or rejection for every possible subtype. The same observed state must induce the same decision. Also give the actions on the supplied trajectory in execution order. The stored trajectory is indexed by periods remaining, so its last entry is processed first.

In the small instance, joint probabilities enumerate public sequences lexicographically in execution order. Conditional probabilities and rewards are supplied directly.

In the medium instance public draws are independent. Use the smallest power of two at least twice the type count as denominator. Add the seed to the zero-based type index and reduce modulo the type count. Divide this remainder by the denominator to get the offset. The equiprobable rewards are minus two minus the offset and four plus three times the offset. Divide the denominator by the type count with remainder. Each type gets the integer quotient in probability units and one extra unit when its shifted index is below that remainder. Each unit has weight one over the denominator.

## Large instance with a known public sequence

The primary task is to minimize the initial upper bound on the conditional optimal expected reward given the entire public sequence. Future subtypes remain hidden. At each state the bound must cover rejection, immediate acceptance and every permitted contingent decision after probing. It is zero at the end or when no acceptance units remain. Cap each excess budget at the number of periods left when indexing states.

When accepting immediately, add the conditional mean reward to the next bound with one fewer acceptance unit. When probing, spend a probe unit and average over subtypes the larger of the reject and accept values.

## Separate online decisions for the large instance

For the separate online trajectory, the current type is unknown when choosing the allocation. Use the remaining budgets and the expected type counts before observing the next arrival. Each type splits its mass into rejection, direct acceptance and probing with a reward threshold. Each threshold accepts an upper tail of the ordered subtypes. Exclude the empty and full tails, which are represented by rejection and direct acceptance.

Maximize the expected reward of the allocation. Its expected acceptances and probes cannot exceed their remaining budgets. Supply two nonnegative resource prices such that the value of the remaining budgets at those prices plus the type counts weighted by their best net rewards equals the reward of the allocation. Net reward deducts the priced resource consumption from expected reward.

Once the public type is observed, choose the largest of the reject, total probe and direct-accept masses, breaking ties in that order. After a probe, accept only if the probe mass that accepts the observed subtype exceeds the mass that rejects it. The realized online reward is recorded separately from the conditional bound.
