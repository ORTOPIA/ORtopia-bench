# Finite-horizon context-based pricing with unknown demand clusters

## Setting

An online retailer has unlimited inventory of every product. A product may attract few searches, so its own sales history can provide little information about how customers respond to price. Products that share demand coefficients can provide information about one another, even when their observed features differ. The retailer initially knows neither which products share coefficients nor how many distinct groups there are.

In each period, the retailer observes the current context of every product, such as its rating, a competitor’s price, or a promotion. It then posts a price for every product. One customer searches for one product, sees its posted price, and decides whether to buy it. The search and purchase decision become feedback for subsequent pricing.

## Sets and indices

- `[n]` contains the product labels from one through `n`. The index `i` denotes a product. `[T]` contains the periods from one through `T` in chronological order. The index `t` denotes a pricing period, and `s` indexes records in a history. Both `n` and `T` are positive integers.
- `[m]` contains the true cluster labels from one through `m`. For a cluster label `j`, `\mathcal N_j` is the set of its products. These sets are fixed, nonempty, disjoint, and together cover `[n]`. With a product index, `\mathcal N_i` denotes the unique cluster containing `i`. The hidden count `m` can range from one to `n`, inclusive.
- `\mathcal X` is the feasible set of extended contexts. Each member starts with one and has a remaining vector of Euclidean norm at most one. `\Theta` is the feasible domain of demand vectors. The model leaves the precise membership rules of these domains abstract.
- `\mathcal T_{i,t}` contains exactly the periods `s` from one through `t` in which the customer viewed product `i`. Its cardinality is `T_{i,t}`. Each initial history `\mathcal T_{i,0}` is empty. A view in period `t` enters that period’s count after posting. Across all products, the histories account for each completed period exactly once.

## Parameters and customer feedback

- **Price bounds.** The common lower price `\underline p` is nonnegative. The common upper price `\bar p` is finite and strictly greater than the lower price. Both endpoints are admissible.
- **Contexts.** For each `i` in `[n]` and `t` in `[T]`, `z_{i,t}` is the observed vector of `d` real covariates, with Euclidean norm at most one. The dimension `d` is a nonnegative integer. Prepending one to the same coordinates gives `x_{i,t}` in `\mathcal X`; the leading coordinate supplies the intercept. The viewed product’s raw and extended contexts are denoted by `z_t` and `x_t`. Contexts may follow a specified sequence or a stochastic process. In the stochastic case, the joint law governs the expectation, and contexts are revealed period by period.
- **Demand coefficients.** Each product `i` has a fixed, hidden vector `\theta_i` in `\Theta`. Its first component is the intercept coefficient, followed by one coefficient for each raw covariate. Together these form `\alpha_i`. Its last component, `\beta_i`, is the scalar price coefficient. The Euclidean norm of each full true vector is at most the common nonnegative constant `L`. Within each `\mathcal N_j`, the full vectors are identical. Between any two distinct clusters, every pair of full vectors has Euclidean distance at least `\gamma`, a strictly positive constant. Equality at this distance is allowed. Thus `m` counts the distinct full vectors.
- **Searches.** In every period `t`, `i_t` is the single product viewed. Each `i` in `[n]` has a strictly positive search probability `q_i`. These probabilities sum to one, are the same in every period, and govern independent searches by successive customers. For each `j` in `[m]`, `\tilde q_j` is the sum of the search probabilities of the products in `\mathcal N_j`. The cluster probabilities also sum to one.
- **Purchases.** The abstract link `\mu` maps the demand predictor to a valid purchase probability throughout the applicable context and price domain. Given the viewed product, its context, and its posted price, `d_{i_t,t}`, abbreviated `d_t`, is a Bernoulli response. A purchase gives one and a nonpurchase gives zero. The retailer observes this response only for the viewed product.

## Decision variables

The retailer chooses `\pi`, an unrestricted adaptive policy consisting of one decision rule `\pi_t` for each `t` in `[T]`. At each admissible posting history, the rule chooses a joint distribution over the continuous prices of all `n` products. A distribution concentrated on one price vector gives a deterministic action. The policy space is generally infinite-dimensional.

Each product price $p_{i,t}$ is one component of the posted vector. The viewed price is $p_t=p_{i_t,t}$.

## Objective

Choose `\pi` to maximize total expected revenue over all periods `t` in `[T]`. In period `t`, take the inner product of `\alpha_{i_t}` and `x_t`, then add the contribution of `p_t` weighted by `\beta_{i_t}`. Applying `\mu` to this scalar gives the conditional purchase probability. The retailer receives `p_t` on a purchase and zero otherwise. The conditional revenue function `r_t`, evaluated at `p_t`, therefore gives the viewed price times that probability.

Take the expectation of this conditional revenue in each period and add the results across the horizon. The current purchase has already been averaged in `r_t`. The outer expectation accounts for the histories induced by the policy, including earlier purchase feedback, policy randomization, product searches, and any stochastic contexts. The true demand vectors and their partition stay fixed throughout this evaluation.

## Constraints

### Information available at posting

For every `t` in `[T]`, the posting history `H_t` consists of the contexts `z_{i,s}` for every `i` in `[n]` through the current period, together with each earlier period’s entire posted vector of prices `p_{i,s}`, viewed product `i_s`, and purchase response `d_s`. At every such history, `\pi_t` generates the joint law of the prices `p_{i,t}` using only this information and the policy’s private randomization. Identical observable histories must give the same conditional action law across hidden demand environments. This lets prices respond to current contexts and past feedback. The current search `i_t`, current response `d_t`, future contexts, true demand vectors, and hidden memberships are unavailable as inputs at posting.

### Posted-price interval

For every `i` in `[n]` and `t` in `[T]`, at every posting history, `p_{i,t}` must be at least `\underline p` and at most `\bar p`. For a randomized policy, the joint price distribution must put probability one on vectors satisfying these bounds in every coordinate. This keeps every posted offer within the permitted interval, including offers for products the customer never views.

### Viewed-price selection

For every `t` in `[T]` and every realized search `i_t`, `p_t` takes the value of `p_{i_t,t}` from the vector already posted in that period. This selects the price used in the purchase probability and revenue calculation. The search triggers no further pricing decision.

## Revenue benchmark

The clairvoyant benchmark uses the true demand coefficients. For each `t` in `[T]`, `p_t^*` is a feasible price maximizing `r_t` for the viewed product at `x_t`. Cumulative regret `R^{\pi}(T)` adds, over all periods, the expected revenue at the benchmark price less the expected revenue at the policy’s viewed price.

## Decisions and evaluation by instance

The small, medium and large instances use a two-period model. The instance gives a prior over three possible product catalogs. Post first-period prices before the view. The feedback consists of the viewed product and a purchase indicator. Second-period prices may depend on this feedback. Maximize total expected revenue, averaging across catalogs with the stated prior.

Use actual prices anywhere in `price_interval`, including the endpoints. The listed prices are examples for a finite search. The first row has one price per product. The second table is indexed by first viewed product, purchase bit (0 or 1), then product. A price schedule fixed before the first view is also valid.

To reconstruct the catalogs use `rng = numpy.random.default_rng(seed)` and set n to `products`. Draw `b = rng.permutation(n) % 3` and `s = rng.choice([-1,1], size=n)`. Use b, (b+s) mod 3 and (b−s) mod 3 as the three label vectors. Redraw both arrays until each vector uses all three labels and the three partitions are pairwise distinct up to relabeling. Next draw contexts with `rng.uniform(-1,1,(2,n))`, then normalize `rng.uniform(0.75,1.25,n)` to sum to one for independent product views each period. For parameters (a,b,c) from the selected row of `cluster_parameters`, the purchase probability is the logistic function of a + b × context + c × price. Sum expected sales revenue over both periods and average the three totals using `latent_prior`. The policy cannot observe the latent catalog.

The empirical instance uses a finite-state pricing policy. Choose the initial prices, a price table by state and time interval, and the next state for each combination of state, viewed item and purchase outcome. The score averages expected revenue over the listed demand hypotheses.
