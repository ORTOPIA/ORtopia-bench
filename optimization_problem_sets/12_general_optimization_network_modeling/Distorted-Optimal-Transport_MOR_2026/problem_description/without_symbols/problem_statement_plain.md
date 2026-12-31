# Distorted optimal transport

## What to decide

You know the individual distributions of two uncertain quantities. Decide how to pair the quantities before observing either outcome. For each quantity, the probability of falling in any Borel set must equal the prescribed probability. Any joint probability distribution meeting these requirements is allowed, including randomized pairings and distributions concentrated on curves.

## How the cost is assessed

Each pair incurs a cost. For each cost threshold, find the probability that cost strictly exceeds the threshold. Apply the specified distortion to this probability. Integrate the result over nonnegative thresholds. For negative thresholds, subtract one from the distorted probability before integrating. Minimize the sum of these two integrals. All three cases have nonnegative costs, so it suffices to integrate from zero to the stated upper limit.

## Three cases

The following rules describe each marginal by its quantile at every rank between zero and one. Each rank is uniform on that interval. You choose how the two ranks depend on each other.

### Small

Both quantities are uniform between zero and one. Cost is their sum, bounded above by two. The complement of a probability is one minus that probability. When the exceedance probability is at most one half, use twice the product of that probability and its complement. Above one half, use one minus twice that product.

### Medium

The first quantile is the sum of one, the rank and its square. The second is twice the rank plus its cube. Cost is the sum of the two quantities, bounded above by six. Square the exceedance probability to obtain the distorted probability.

### Large

Start with the fourth power of the sum of one and the rank. For the first quantile, multiply this number by the cube of the sum of two and the rank. For the second, divide it by the cube of the difference between three and the rank. Cost is the product of the positive parts of the two quantities, where the positive part is the larger of the quantity and zero. Both quantities are positive. Cost is bounded above by eight hundred and sixty-four.

Take the second, fifth and ninth powers of the probability that cost is at or below the threshold. Average them with respective weights of one quarter, one half and one quarter. Subtract the average from one to obtain the distorted exceedance probability.

## What to report

Solve each case separately. Describe the joint law completely, explain why it preserves both marginals and give its value with an optimality argument. For an approximate solution, give the cost of a feasible plan and a verifiable lower bound.
