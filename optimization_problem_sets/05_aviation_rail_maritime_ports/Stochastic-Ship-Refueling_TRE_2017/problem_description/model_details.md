# Stochastic ship refueling dynamic program

## Voyage and decision timing

A shipping operator manages fuel purchases for a ship following a prescribed sequence of port calls. Unit fuel prices can fluctuate between calls, and actual fuel consumption can vary from leg to leg with sailing and sea conditions. The operator chooses whether to buy fuel and how much to buy at each departure call while keeping enough fuel on board for the next leg. Special refueling contracts and carbon emissions are outside the scope of the model.

The probability laws are known as input data. At each nonterminal call `i`, the operator observes the current unit price `p_i` and the fuel remaining before purchase `q_i^r`, then selects the purchase `x_i`. The current leg's actual consumption `q_i^c` and the next call's actual price `p_{i+1}` are still unknown when this choice is made. The ship then sails the leg, incurs its realized fuel consumption, and reaches the next call, where the new price and remaining fuel are observed.

## Sets, indices, and state domains

- `I` is the nonempty finite sequence of prescribed port calls in voyage order. A call is identified by its position. Repeated port names therefore count as separate calls.
- `n` is the number of positions in `I` and the index of the terminal call. Any supplied count must agree with the length of the itinerary.
- The port-stage index `i` ranges from the first call through the terminal call. Leg and purchase indices use the same voyage order and end immediately before the terminal call. Leg `i` connects call `i` to the immediately following call. An itinerary with one call has no legs or purchase stages.
- At any call `i`, the state consists of `p_i` and `q_i^r`. The price coordinate ranges over its closed price interval, and the fuel coordinate ranges from zero through `V`, inclusive. Reachability within these coordinate ranges depends on the observed initial state, the probability model, and the purchase policy.
- At each admissible nonterminal state, the domain of `x_i` is the closed real interval specified by Maximum-consumption purchase protection (3) and Post-purchase tank capacity (4).

## Input data and derived quantities

- `V` is the finite, nonnegative tank capacity. Purchases, fuel remaining, and consumption use the same fuel-quantity unit. All unit prices use the same currency and fuel-quantity unit.
- `p_i^{low}` and `p_i^{high}` are finite real lower and upper price bounds for each call `i`. The lower bound may equal the upper bound and cannot exceed it. `\tilde p_i` is the random arrival unit price with a known marginal law assigning probability one to the closed interval between these bounds. `p_i` is its observed realization.
- `\bar p_i` is the mean of `\tilde p_i` at each call, including the terminal call. Compute it by averaging the price under its marginal law. The bounds make this mean finite and place it within the price interval. Any supplied mean must agree with that expectation.
- `q_i^{cMin}` and `q_i^{cMax}` are finite real lower and upper consumption bounds for each leg `i`. The lower bound may equal the upper bound and cannot exceed it. `\tilde q_i^c` is the random leg consumption with a known marginal law assigning probability one to that closed interval, and `q_i^c` is its realization. The consumption and transition data must be compatible with the arrival fuel domain.
- `p_1` and `q_1^r` are the observed first-call unit price and the fuel on arrival before any purchase. The initial price must be within the first call's price bounds and compatible with its price law as an observation. The initial fuel may be anywhere from zero through `V`, inclusive.
- `\tilde q_i^r` is the random fuel remaining on arrival at call `i`, and `q_i^r` is its observed realization. After the initial call, these quantities are determined by the initial fuel, the policy's purchases, and the stochastic and realized fuel balances.

### Probability law for the transition

For each nonterminal stage `i`, the instance specifies the applicable joint law of the next unit price `\tilde p_{i+1}` and the current leg consumption `\tilde q_i^c` for the Bellman expectation. The law may be state-independent or depend on the observed coordinates `p_i` and `q_i^r`. It must be normalized, respect the next call's price bounds and the current leg's consumption bounds, and be compatible with the specified marginal laws under the exogenous probability model. State-conditional marginals may differ from the unconditional marginals. For every admissible state and purchase, the law and the fuel balance must place the next state within its coordinate domain with probability one.

The two marginal laws alone leave the applicable joint law and dependence across stages unspecified. The transition expectation must be evaluable using the two observed state coordinates. A probability model that requires additional history to determine the expectation cannot be used with this state description unless the required expectation is determined by the stated state. Use a conditional law only on its specified domain. Conditioning on a null event alone determines no law. Any transition law needed by the recursion at a state outside the specified conditional domain must be supplied explicitly as instance data.

### Optional finite-atom input encoding

One exact input subfamily uses a finite list of atoms for the first-call price and a finite list of joint price-consumption atoms for each leg. In this subfamily the joint law at a given stage is constant across states and histories. Its two coordinates may be dependent. Each list is nonempty, its atom coordinates are finite and within the relevant bounds, and its masses are finite, nonnegative, and total one. The observed `p_1` must have positive mass in the first-call law. Project each joint law onto its price and consumption coordinates, adding the masses of coincident projected values. The projections must agree with the next call's price law and the current leg's consumption law. Each positive-mass joint atom has nonnegative consumption, as required to keep arrival fuel within `V` when the operator fills the tank before sailing. The expectation weights next-state values by the specified joint masses. Zero-mass atoms contribute nothing to the expectation. The general model allows bounded laws beyond this encoding and retains continuous fuel and purchase domains throughout.

## Decision variables and value functions

- `x_i` is the continuous amount of fuel purchased at a nonterminal call `i` at the observed state. The policy specifies one such choice for each admissible state at each nonterminal call. A purchase of zero is available whenever the bounds permit it.
- `c_i` is the expected cost from nonterminal call `i` to the end of the voyage with `p_i` and `q_i^r` observed and `x_i` fixed, and with all later purchases optimized.
- `u_i` is the minimum expected remaining purchase cost at call `i` for the observed `p_i` and `q_i^r`. It also optimizes the current purchase at a nonterminal call. The terminal value `u_n` is specified separately below.
- `x_i^*` denotes a purchase attaining the Bellman minimum at the state when such a purchase exists. The recursion determines the value functions and any attaining actions.

## Objective

From the observed first-call price `p_1` and arrival fuel `q_1^r`, choose the state-dependent purchases `x_i` across the nonterminal calls to minimize total expected voyage fuel purchase cost. Each nonterminal call incurs the cost of the chosen quantity at its observed unit price. Future purchases respond to the states observed at their own calls. The resulting minimum is `u_1` evaluated at the observed first-call state. A one-call voyage has zero purchase cost.

## Constraints

### Arrival price domain

At every call `i`, including the terminal call, the observed `p_i` must be at least `p_i^{low}` and at most `p_i^{high}`. Both endpoints are allowed, and the law of `\tilde p_i` assigns probability one to this range.

### Arrival fuel domain

At every call `i`, including the terminal call, the observed arrival fuel `q_i^r` before any purchase must be at least zero and at most `V`. Empty and full tanks are both within the arrival domain.

### Leg consumption domain

For each leg `i`, the realized consumption `q_i^c` must be at least `q_i^{cMin}` and at most `q_i^{cMax}`. Both endpoints are included, and this is the range required of the law of `\tilde q_i^c`.

### Stochastic fuel balance (1)

For each leg `i`, construct `\tilde q_{i+1}^r` by adding the purchase `x_i` to the random current arrival fuel `\tilde q_i^r` and subtracting the random leg consumption `\tilde q_i^c`. In this stochastic transition, `x_i` is the action prescribed by the policy at the state observed before departure.

### Realized fuel balance (2)

For each leg `i` and each realization, the next arrival fuel `q_{i+1}^r` equals the observed departure-call arrival fuel `q_i^r` increased by the actual purchase `x_i` and reduced by the realized consumption `q_i^c`. This is the pointwise update of the onboard fuel after sailing.

### Maximum-consumption purchase protection (3)

At every nonterminal call `i` and each admissible state, the purchase `x_i` must be at least the larger of zero and the shortfall of the observed fuel `q_i^r` below the declared consumption upper bound `q_i^{cMax}`. This ensures enough departure fuel to cover the specified maximum leg consumption at any observed `p_i`. The declared upper bound applies even when its endpoint has zero probability.

### Post-purchase tank capacity (4)

At every nonterminal call `i` and each admissible state, the purchase `x_i` may be at most the unused tank capacity on arrival, found by deducting `q_i^r` from `V`. Filling the tank exactly is allowed. Together with the purchase lower bound, this gives a nonempty purchase interval exactly when `q_i^{cMax}` is at most `V`. If `q_i^{cMax}` equals `V`, filling to capacity is the only purchase allowed by these bounds. A declared upper bound above `V` makes the interval empty.

### Bellman action minimization (5)

At every nonterminal call `i` and each admissible observed pair of coordinates `p_i` and `q_i^r`, set `u_i` to the minimum of `c_i` over all real purchases `x_i` in the closed interval given by the two purchase bounds. Evaluate `c_i` at the same observed state for each candidate purchase. Any purchase that attains the minimum is an action `x_i^*` at that state.

### Bellman cost at a fixed purchase (6)

At every nonterminal call `i`, for each admissible observed state and each feasible `x_i`, define `c_i` by adding the immediate purchase cost to the expected next-call value. Compute the immediate cost by charging `p_i` for each unit of `x_i`. For the continuation, evaluate `u_{i+1}` at the random next unit price `\tilde p_{i+1}` and random next arrival fuel `\tilde q_{i+1}^r`. At the observed current state, the latter is obtained by increasing `q_i^r` by the fixed purchase `x_i` and deducting `\tilde q_i^c`. Take the expectation `\mathbb E` of the resulting next-state value under the applicable joint law of `\tilde p_{i+1}` and `\tilde q_i^c`. Both uncertainties remain inside this expectation, and the continuation value already optimizes later purchases at their observed states. The current purchase is fixed before taking the expectation and is optimized in Bellman action minimization (5).

### Terminal value (7)

For every terminal state, `u_n` is zero for all `p_n` within the terminal price bounds and all `q_n^r` from zero through `V`, inclusive. Purchases end before call `n`. Positive fuel remaining at the terminal call is admissible and has zero terminal value.
