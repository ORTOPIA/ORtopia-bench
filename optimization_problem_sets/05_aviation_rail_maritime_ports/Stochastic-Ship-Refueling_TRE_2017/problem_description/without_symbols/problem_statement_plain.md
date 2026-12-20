# Stochastic ship refueling dynamic program

A shipping operator buys fuel for a ship following a fixed itinerary. Fuel prices vary across port calls, and the fuel the ship will use on its next leg is uncertain when it departs. The operator decides how much fuel to buy at each departure call so that the ship carries enough for the next leg and stays within tank capacity. The objective is to minimize total expected fuel purchase cost over the voyage.

## Itinerary, data, and observations

The itinerary has a finite number of prescribed port calls and includes at least one call. Each call is identified by its position in the itinerary, so repeated visits to the same port count separately. Each sailing leg connects a call to the next call. Tank capacity is finite and nonnegative. Purchases, consumption, and remaining fuel are measured in the same fuel unit. All prices are quoted in the same currency per fuel unit.

At each call, including the final call, the arrival fuel price has a known marginal distribution. With probability one, the price lies between its stated finite lower and upper bounds, including both endpoints. The mean price is the expected price under that marginal distribution and lies within the same bounds. On arrival, the operator observes the price and the amount of fuel remaining before any purchase. These two observations form the arrival state. The price lies within the bounds for that call, and the remaining fuel is between zero and tank capacity, inclusive. The first arrival state is already observed, and the first observed price must be compatible with the price distribution for that call.

Each leg has a known marginal distribution of fuel consumption. With probability one, consumption lies between its stated finite lower and upper bounds, including both endpoints. For both prices and consumption, a lower bound may equal its corresponding upper bound.

At each call before the final one, the operator first observes the arrival state and then chooses how much fuel to buy. The purchase quantity is a real number. The actual fuel consumption on the upcoming leg and the fuel price at the next call are still unknown when the purchase is chosen. A policy specifies a purchase for every admissible arrival state at each call before the final one. At the next call, the operator observes the new price and remaining fuel. Which states the ship can reach depends on the initial state, the probability model, and the policy.

## Purchase limits and fuel balance

At each admissible state before the final call, subtract the arrival fuel from the declared upper bound on consumption for the upcoming leg. The minimum permitted purchase is the greater of that difference and zero. This ensures a nonnegative purchase and enough departure fuel to cover the declared upper bound at any current price. The same limit applies even when the probability of consuming exactly that amount of fuel is zero. The maximum permitted purchase is the tank space available on arrival. Every real quantity between the purchase limits, including both endpoints, is permitted.

The operator may buy zero fuel when the arrival fuel is at least as large as the consumption upper bound. A permitted purchase exists exactly when that upper bound is at most the tank capacity. If the bound equals the capacity, the operator must fill the tank.

On every leg, the fuel remaining at the next arrival equals the fuel remaining at the current arrival plus the purchase prescribed for the observed departure-call state, minus the fuel consumed on the leg. This balance applies to the random quantities and to each realized outcome. The starting fuel, purchases, and leg consumption therefore determine all subsequent arrival fuel amounts.

## Transition law and expected cost

Independence is assumed neither between price and fuel consumption nor across legs. For each call before the final one, the instance supplies the joint probability law of the next-call price and the upcoming leg’s fuel consumption for computing the expected cost of continuing the voyage. This law may be the same across states or may depend on the two observed components of the current state. Its total probability is one. It respects the next-call price bounds and the current-leg consumption bounds and is consistent with the stated marginal distributions under the exogenous probability model. A marginal distribution conditional on the current state may differ from the corresponding unconditional distribution. For each admissible state and each permitted purchase, this law and the fuel balance must place the next arrival state within its price and remaining-fuel bounds with probability one.

For each fixed candidate purchase, the expected continuation cost must be evaluable from the two observed components of the current state. A conditional law applies only on its specified domain. If the recursion requires an expectation at a state outside that domain, the instance must explicitly supply the law for that state. A conditioning event with probability zero cannot by itself determine a conditional law. Sets of outcomes with probability zero contribute zero to the expectation.

For a given admissible state and a fixed permitted purchase, the expected remaining fuel purchase cost is the immediate cost plus the expected minimum cost from the next arrival onward. The immediate cost is the purchase quantity multiplied by the observed unit price. To compute the continuation expectation, keep the current purchase fixed and let the next-call price and the current leg’s consumption vary under their applicable joint law. For each outcome, use the fuel balance to obtain the next arrival fuel and evaluate the minimum remaining cost at that fuel amount and the next-call price.

At each admissible state before the final call, the minimum expected remaining purchase cost is obtained by minimizing this sum over the entire continuous interval of permitted purchases. Any purchase that attains the minimum is optimal at that state. At the final call there is no purchase, and the remaining cost is zero at every terminal state within the final-call price bounds and the fuel bounds from zero to tank capacity. Positive fuel remaining within capacity is allowed and has zero terminal value.

Starting from the observed first-call state, choose a policy that minimizes total expected fuel purchase cost. The objective value is the minimum expected remaining cost at that state. If the itinerary consists of a single call, there are no legs or purchases and the cost is zero.
