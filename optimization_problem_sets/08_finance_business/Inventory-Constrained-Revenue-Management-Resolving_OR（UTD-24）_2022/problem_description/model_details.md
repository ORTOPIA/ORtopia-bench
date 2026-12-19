# Finite-horizon stochastic dynamic pricing with inventory-capped sales

A retailer starts a selling season with fixed inventory. At the beginning of each period, the retailer observes the stock of each product and posts prices before demand is known. The price vector determines the distribution of current demand. Opening stock caps sales product by product, and closing stock determines the inventory available for the next pricing decision. The retailer chooses a pricing policy to maximize expected revenue over the season.

## Sets and indices

- `n` is the positive integer number of products. `[n]` indexes the products from one through `n`. The index `k` identifies the same product in every price, demand, noise and inventory vector.
- `T` is the positive integer number of consecutive selling periods. The forward period index `t` runs through `\{1,\ldots,T\}` in chronological order. Index zero refers to the time before the first sale. Assumption B4 uses a countdown index, described below.
- `\mathcal{P}` is the continuous, infinite set of feasible posted price vectors in the nonnegative price space `\mathbb{R}_+^n`, with the scalar extended-endpoint allowance in A1. The attainable mean demand rates form the interval `[\underline d,\overline d]` for one product and the set `\mathcal{D}` for multiple products.
- `\Omega` is the set of possible outcomes, `\mathcal{F}` is the event sigma-algebra, and `\Pr` is the probability measure. In forward time, `\mathcal{F}_t` represents information through the end of period `t`. `\mathcal{F}_0` represents information before the first demand draw. The model specifies its timing and leaves its events unspecified.

## Parameters and demand assumptions

`\mathbf{y}_0` is the fixed, nonnegative vector of opening stocks in physical units. Fractional stock is permitted. `\mathbf{x}_T` is the corresponding initial stock per selling period, with `x_T(k)` denoting its component for product `k`.

The retailer knows the stationary demand-rate function `\mathbf{f}` and the stationary price-conditional noise law `Q`. At each feasible price vector, `\mathbf{f}` gives the vector of nonnegative conditional mean demands, and `Q` gives the joint distribution of deviations from those means. The noise `\xi_t` is an adapted martingale difference. Its period `t` value is observable by the end of that period, and its conditional mean given the preceding information is zero. The multiple-product assumptions write the noise vector as `\boldsymbol{\xi}_t`.

`W_2` measures distance between two noise laws `Q` and `Q'`. A coupling `\Xi` is any joint law for a pair of draws with first marginal `Q` and second marginal `Q'`. For each coupling, take the root mean square distance between the paired draws. `W_2` is the infimum of this quantity over all such couplings. The distance between draws is absolute difference for one product and Euclidean distance for multiple products.

### Single-product inputs

- **A1.** The scalar demand-rate function `f` is strictly decreasing on the price interval `[\underline p,\overline p]`. The lowest price `\underline p` induces the highest mean rate `\overline d`, and the upper price endpoint `\overline p` induces the lowest mean rate `\underline d`. The upper price endpoint may be positive infinity, and the lower rate may be zero. The inverse `f^{-1}` gives the inducing price at every rate in `[\underline d,\overline d]`.
- **A2.** At a mean demand rate `d`, the rate-based revenue function `r` values that rate at the price returned by `f^{-1}` by multiplying the two. This function is strictly concave. Throughout the rate interval its second derivative is at most the negative of a fixed positive constant `m`. Its maximizer lies strictly between the two rate endpoints.
- **A3.** Throughout the rate interval, the third derivative of `r` exists and has absolute value at most the finite nonnegative constant `M`. For every pair of rates `d` and `d'` in the interval, the absolute difference in their rate-based revenues is at most the positive constant `C` times the absolute difference between the rates.
- **A4.** In every forward period `t`, conditional on the posted scalar price `p_t`, the noise `\xi_t` has the law assigned by `Q` to that price and is independent of all preceding noises. Its conditional mean is zero almost surely both when conditioning on `p_t` and when conditioning on `\mathcal{F}_{t-1}`. Its absolute value is at most the finite nonnegative constant `B_\xi` almost surely.
- **A5.** For every pair of feasible prices `p` and `p'`, the `W_2` distance between their noise laws is at most the positive constant `L` times the absolute difference between the two mean rates returned by `f`.

### Multiple-product inputs

- **B1.** For two or more products, `\mathbf{f}` is a bijection from `\mathcal{P}` onto `\mathcal{D}`. The inverse `\mathbf{f}^{-1}` returns the unique price vector inducing a given attainable mean rate vector. A product's rate may depend on other products' prices. `\mathcal{D}` is a convex, compact subset of `\mathbb{R}_+^n` with nonempty interior and contains the zero vector `\mathbf{0}`.
- **B2.** At a mean demand rate vector `\mathbf{d}`, the rate-based revenue function `r` takes the inner product of that vector with its inducing price vector from `\mathbf{f}^{-1}`. This function is strictly concave and its maximizer lies in the interior of `\mathcal{D}`. Throughout `\mathcal{D}`, its Hessian is bounded above in the semidefinite order by the negative of the positive constant `m'` times the identity matrix `I_n`. This curvature condition applies to the fixed revenue function.
- **B3.** The derivatives of `r` through order three are continuous in the interior of `\mathcal{D}`.
- **B4.** In this assumption, `t` counts the periods remaining, including the current period, from `T` down to one. In this convention `\mathcal{F}_t` records the noises from the start of selling through the current period, and `\mathcal{F}_{t+1}` denotes the information before the current draw. At the first draw, the latter is the initial information denoted by `\mathcal{F}_0` in forward time. In each period, conditional on any posted vector `\mathbf{p}_t` in `\mathcal{P}`, the noise `\boldsymbol{\xi}_t` has the law assigned by `Q` to that vector and is independent of all preceding noise vectors, which carry larger countdown indices. Its conditional mean is the zero vector almost surely both given `\mathbf{p}_t` and given `\mathcal{F}_{t+1}`. Its Euclidean norm is at most the finite nonnegative constant `B_\xi` almost surely. Components for different products may be correlated within a period.
- **B5.** For every pair of feasible price vectors `\mathbf{p}` and `\mathbf{p}'`, the `W_2` distance between their joint noise laws is at most the positive constant `L` times the Euclidean distance between the mean rate vectors returned by `\mathbf{f}`.

## Decision variables and resulting quantities

The decision is the admissible policy `\pi`, a tuple containing one inventory-to-price function `\pi_t` for each forward period `t`. Each function assigns a feasible price vector to each nonnegative opening inventory vector. The resulting posted price decision is `\mathbf{p}_t`, with `p_t(k)` denoting the price of product `k`. The optimization ranges over all functions satisfying the policy, feasibility and information conditions below. This is an infinite-dimensional stochastic control problem with a finite selling horizon.

Once the price is posted, the demand draw determines the realized demand vector `\mathbf{d}_t`, the scalar realized revenue `r_t` and the closing inventory vector `\mathbf{y}_t` through the following relations.

## Objective

Choose an admissible `\pi` that maximizes its expected total realized revenue `R^{\pi}` for the given horizon `T` and normalized initial inventory `\mathbf{x}_T`. Starting with physical stock `\mathbf{y}_0`, add `r_t` over all forward selling periods and take the expectation under the chosen policy. In each period, evaluate `\pi_t` at that period's opening inventory before drawing noise under the law for the resulting price. In this way the expectation accounts for the policy's effect on both current sales and subsequent inventory.

## Constraints

### Initial inventory normalization

Before the first pricing decision, for each product `k` in `[n]`, divide its physical opening stock in `\mathbf{y}_0` by the number of periods `T` to obtain its component of `\mathbf{x}_T`. Scaling that component back by `T` gives the stock available at the start of selling.

### Policy evaluation

In every forward period `t` and on every realized history, obtain `\mathbf{p}_t` by applying `\pi_t` to the opening inventory `\mathbf{y}_{t-1}`. Two histories reaching the same opening inventory in the same period receive the same price vector.

### Feasible posted price

In every forward period `t`, the entire vector `\mathbf{p}_t` must belong to `\mathcal{P}`. This enforces feasibility of the combination of prices posted together. For one product, the posted price lies in the interval specified in A1.

### Nonanticipation

In every forward period `t`, the posted price `\mathbf{p}_t` must be measurable with respect to `\mathcal{F}_{t-1}`. The retailer sets the price using information available before the current demand draw. In the first period, applying `\pi_1` to the fixed inventory `\mathbf{y}_0` gives a deterministic price.

### Realized demand

In every forward period `t`, evaluate `\mathbf{f}` at the posted vector `\mathbf{p}_t`. For each product `k` in `[n]`, add the corresponding component of the current noise `\xi_t` to its mean demand to obtain its component of `\mathbf{d}_t`. The conditional support of realized demand is the support of the noise law at that price translated by the mean demand vector. The law determines the sign and integrality of individual realizations.

### Realized revenue from capped sales

In every forward period `t`, take the smaller of realized demand in `\mathbf{d}_t` and opening stock in `\mathbf{y}_{t-1}` separately for each product `k` in `[n]`. Multiply that sales quantity by the product's posted price `p_t(k)` and add the amounts across all products to obtain `r_t`. When demand exceeds a product's available stock, only its opening stock earns revenue in that period.

### Ending inventory

In every forward period `t`, for each product `k` in `[n]`, subtract its realized demand in `\mathbf{d}_t` from its opening stock in `\mathbf{y}_{t-1}`. Take the greater of this difference and zero as its component of `\mathbf{y}_t`. This determines nonnegative closing stock through the final period. Whenever another period remains, this vector is the opening inventory for its pricing rule.

## Reference policy and evaluation for the ten published instances

All ten inputs use one product, a known affine demand curve and a continuous price interval. The reference policy selects from four prices at each remaining-inventory state. Their mean demands are 1, 2, 3 and 4 units. A fresh independent three-point shock changes realized demand by −1, 0 or +1 unit, and sales are capped by stock on hand. Backward induction chooses the best policy on this four-price menu. Forward evaluation gives its expected revenue under the input demand law. The original continuous-price problem has a separate upper bound.
