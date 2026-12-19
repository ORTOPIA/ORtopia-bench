# Nonparametric minimax regret for dynamic pricing

## Scenario

A seller has a fixed initial stock of one product and a finite selling season. The seller can change the posted price and continuously observes realized demand. A price affects both current revenue and what the seller can learn about demand before the season ends. Unsold units have zero salvage value. The seller knows the class of possible demand functions and a price that shuts off sales. The true demand function is unknown at the start of the season.

The seller evaluates a pricing policy by the fraction of revenue it loses relative to a deterministic benchmark that knows the true demand function from the outset. Both face the same initial stock, selling horizon and price choices.

## Sets and indices

- The selling horizon contains all real times from zero through `T`, including both endpoints. The symbols `t` and `s` denote times on this horizon. The history available at `t` starts at zero and ends strictly before `t`.
- The admissible price set contains the entire closed ordinary price interval from `\underline p` through `\bar p`, together with the single designated shutoff price `p_\infty`. The symbols `p` and `p'` denote individual prices. The global domain of the demand function is the set of nonnegative real numbers `\mathbb R_+`.
- For a given demand function `\lambda`, the ordinary demand-rate interval contains every rate from demand at `\bar p` through demand at `\underline p`, including both endpoints. The symbols `l` and `l'` denote demand rates. The interpolation weight `\alpha` ranges from zero through one.
- `\mathcal L` is the nonparametric class of regular demand functions satisfying the demand, revenue, shutoff and Assumption 1 restrictions below. The price data and the four class constants must jointly admit at least one such function.
- `\mathcal P` is the class of seller policies satisfying the strict-past information rule and price-path regularity below. Each policy must meet the seller's inventory and price restrictions under every member of `\mathcal L`. Posting the shutoff price throughout the season is admissible.

## Parameters

- `x` is the finite, strictly positive initial inventory in units of product. It may be nonintegral even though realized sales come in whole units.
- `T` is the finite, strictly positive time at which sales end.
- `\underline p` and `\bar p` are the finite, strictly positive lower and upper ordinary prices. The lower price is strictly smaller than the upper price.
- `p_\infty` is the known shutoff price. It may be a finite positive price or positive infinity.
- `M` is the common bound on the absolute demand rate at ordinary prices. `\underline K` and `\bar K` are the lower and upper demand-slope constants. The lower constant may equal the upper constant but cannot exceed it. `m` is the minimum required peak revenue rate. All four constants are finite and strictly positive.
- `N(\cdot)` is a unit-rate Poisson counting process in operational time. It starts at zero and has independent increments over disjoint operational-time intervals. The count over an interval of positive length has a Poisson distribution with mean equal to that length. An interval of zero length contributes zero arrivals.

## Decision variables

- `\pi` is the seller's decision. It selects a policy in `\mathcal P` that maps each time and available history to a price. The same rule operates under every possible true demand function.
- `\lambda` is nature's decision. Once the seller's policy is fixed, nature selects one function from `\mathcal L` for the entire horizon. That function determines the seller's demand law and the benchmark used to evaluate the policy.
- `p(\cdot)` is the deterministic price path chosen inside the benchmark for a fixed, known `\lambda`. In the seller's problem, the same symbol denotes the stochastic price path induced by `\pi` and the observed history.

## Objective

For fixed `x` and `T`, the seller takes the infimum over `\pi` in `\mathcal P` of worst-case relative revenue regret, as in (8). For each fixed `\pi`, the worst-case value in (7) is the supremum of `\mathcal R^\pi` over all `\lambda` in `\mathcal L`. Each comparison uses the same `\lambda` for the seller and the benchmark. Nature's choice ranges over the whole class without a probability prior. The infimum and supremum define the objective even when their values are only approached.

## Constraints and defining relationships

### Non-increasing demand

Every `\lambda` in `\mathcal L` assigns a nonnegative demand rate to every price in `\mathbb R_+`. For any two such prices `p` and `p'`, raising the price can only reduce demand or leave it unchanged.

### Inverse demand

For each `\lambda`, its inverse demand function `\gamma` recovers the price associated with a demand rate. At every ordinary price `p`, applying `\gamma` to the rate that `\lambda` assigns to `p` must return that same price.

### Revenue as a function of demand rate

For each `\lambda` and each rate `l` in the domain of its inverse demand function, `r` gives the revenue per unit time. Multiply the rate `l` by the unit price that `\gamma` assigns to that rate. The shutoff evaluations are specified below.

### Revenue at an ordinary price

For every `\lambda` and every ordinary price `p`, evaluating `r` at the rate induced by `p` gives the posted price multiplied by the demand rate that `\lambda` assigns to it. This is the benchmark's instantaneous revenue at that price.

### Revenue concavity

For each `\lambda`, choose any two rates `l` and `l'` in the domain of `r` and any weight `\alpha` from zero through one. Give the first rate weight `\alpha` and the second the remaining weight. Revenue rate `r` at the weighted average rate must be at least the weighted average of the two revenue rates, using the same weights.

### Finite shutoff

When `p_\infty` is finite, every `\lambda` in `\mathcal L` gives zero demand at that price. The corresponding revenue rate `r` is also zero. Posting this price stops sales.

### Infinite shutoff

When `p_\infty` is positive infinity, evaluate the shutoff revenue rate for each `\lambda` by taking the limit of the revenue rate `r` at the demand induced by price `p` as `p` tends to positive infinity. This limit must be zero, which implies that the demand rate also tends to zero. These limiting values apply at the shutoff action.

### Assumption 1(i), bounded demand

For every `\lambda` in `\mathcal L` and every ordinary price `p`, the absolute value of the demand rate at `p` is at most `M`. The same cap applies throughout the ordinary price interval and across the class.

### Assumption 1(ii), direct demand Lipschitz bound

For every `\lambda`, choose `p` and `p'` independently anywhere in the closed ordinary price interval. The absolute difference between their demand rates cannot exceed the absolute price difference multiplied by `\bar K`. This bounds how much a price change can alter demand.

### Assumption 1(ii), inverse demand Lipschitz bound

For the current `\lambda`, choose `l` and `l'` independently anywhere from demand at `\bar p` through demand at `\underline p`, endpoints included. The absolute difference between the prices that `\gamma` assigns to these rates cannot exceed the absolute rate difference multiplied by the reciprocal of `\underline K`.

### Assumption 1(iii), minimum peak revenue

For every `\lambda` in `\mathcal L`, at least one ordinary price `p` must yield a revenue rate of at least `m` when multiplied by its demand rate. The requirement applies to the maximum over the entire closed ordinary price interval.

### Nonanticipating policy

At each `t` on the horizon and under each `\lambda`, the price chosen by `\pi` may depend on `t`, the known inputs, and the history of posted prices and observed cumulative demand `D` strictly before `t`. The price must be measurable with respect to that information. At time zero the observed history is empty.

### Policy price-path regularity

Under each `\lambda`, every price path `p(\cdot)` induced by `\pi` is right-continuous at each time before `T` and has a left limit at every positive time through `T`. This permits price jumps while specifying the path's behavior on either side of a change.

### Controlled demand intensity

For every policy `\pi`, demand function `\lambda` and time `t` on the horizon, the current intensity `\lambda_t` is the demand rate that `\lambda` assigns to the price posted at `t`. The intensity is zero at shutoff.

### Controlled cumulative demand (1)

For each `\pi`, `\lambda` and time `t`, accumulate the controlled intensity over calendar time from zero to `t` by integration. Use that accumulated intensity as the operational time at which to read `N(\cdot)`. The resulting integer count `N^\pi` at `t` is the cumulative demand `D` at that time. The seller observes this count continuously.

### Almost-sure seller inventory limit (2)

For the same `\pi` under every `\lambda` in `\mathcal L`, the total number of realized sales counted by `N^\pi` over the entire horizon must be at most `x` with probability one. This probability is taken under the demand law induced by that policy and that demand function.

### Seller's admissible prices (3)

At every time `s` from zero through `T` and under every `\lambda` in `\mathcal L`, the price posted by `\pi` must lie in the closed interval from `\underline p` through `\bar p` or equal `p_\infty`.

### Expected seller revenue (4)

For each `\pi` in `\mathcal P` and `\lambda` in `\mathcal L`, start with stock `x` and add the price posted at each sale counted by `N^\pi` through `T`. The expectation of this total under the controlled demand law is `J^\pi`. Shutoff generates no sale events, and stock left at `T` contributes zero revenue.

### Deterministic benchmark inventory limit (5)

For fixed `\lambda`, evaluate demand at each price along a candidate deterministic path `p(\cdot)` and integrate that demand rate over the entire horizon. The accumulated demand must be at most `x`. This limits the inventory consumed by each path considered in the benchmark.

### Deterministic benchmark admissible prices (5)

For fixed `\lambda`, every candidate deterministic path `p(\cdot)` must use an admissible price at every `s` from zero through `T`. It may use any price from `\underline p` through `\bar p`, including the endpoints, or the single shutoff price `p_\infty`.

### Full-information benchmark value (5)

For each `\lambda` in `\mathcal L`, the benchmark knows that function at time zero and uses the same `x` and `T` as the seller. Along each deterministic path `p(\cdot)` satisfying both benchmark constraints, evaluate `r` at the demand rate induced by each posted price and integrate that revenue rate over the horizon. `J^D` is the supremum of the resulting revenues over those paths.

### Relative revenue regret (6)

For each `\pi` in `\mathcal P` and `\lambda` in `\mathcal L`, divide expected seller revenue `J^\pi` by benchmark revenue `J^D` for the same `x`, `T` and `\lambda`. Subtract the resulting share from one to obtain `\mathcal R^\pi`, the fraction of benchmark revenue lost. The positive peak revenue requirement guarantees an ordinary price with positive revenue rate. The benchmark can post that price for a positive duration short enough to respect `x` and then shut off, so its revenue is strictly positive. Expected seller revenue lies between zero and benchmark revenue, and regret lies between zero and one, inclusive.

Report an admissible pricing policy and its worst-case relative regret over the entire nonparametric demand class, or a certified bound when its exact worst-case regret is unknown. Give lower and upper bounds on the minimax value over all admissible policies, even when that value is only approached. The lower bound applies to every admissible policy, and a uniform guarantee for one feasible policy supplies an upper bound. State whether the optimal value is determined and whether the reported policy is proved to attain it. When the bounds differ and no further proof determines the value, report the interval and leave the optimum unknown.

## Ten finite benchmark instances

The accompanying finite instances retain each original market’s inventory and selling horizon. One of two demand curves is selected once and stays hidden throughout the season. At each observation epoch, the seller uses observed sales to quote a regular price or shut off. Submit a replayable pricing policy and its largest relative revenue loss across the two markets. The original minimax regret over the full nonparametric class has its own bound certificate. [Model and data](../data_instances/README.en.md)
