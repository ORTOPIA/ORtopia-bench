# Replenishing a single item when a missed sale is lost

## The planner’s decision

A retailer reviews one item at the start of each period. An order takes a fixed number of periods to arrive. If a customer wants more than the retailer can supply, the retailer loses the unfilled part of the sale. Stock left on the shelf carries into the next period and incurs a holding charge. The planner needs an ordering rule that minimizes the expected total of these two costs over the periods charged by the contract described below.

The inputs are the positive holding charge per unit per period, the positive penalty per unit of lost demand, the number of ordering periods, the delivery lead time, and the demand distribution. The ordering horizon and lead time are positive whole numbers of periods, with the horizon longer than the lead time. Demand is nonnegative, varies at random, and has a finite third moment. Each period’s demand is an independent draw from the same distribution.

## What happens in a period

At the start of the period the planner knows the stock carried over and the quantities due in each of the next delivery slots, including the slot due now. There is one slot per period of lead time. The retailer first receives the front shipment. Before seeing demand, the planner places an order, removes the received shipment from the schedule, advances the other shipments one slot, and puts the new order at the back. An order placed today arrives exactly one lead time later. The planner can use the horizon, current period, opening stock, opening delivery schedule, lead time, unit costs, and demand law. The rule may randomize. It has no access to the current demand realization or to future realizations.

Demand then arrives independently of the stock available after receipt. Sales use that stock up to the quantity requested. The retailer carries forward any surplus and loses any shortfall. At period end it charges holding cost on the surplus and the lost-sales penalty on the shortfall. At most one of the two amounts is positive. Under a given rule, the stock, outstanding deliveries, losses, and costs are jointly defined on the same probability space.

Ordering starts in period one and ends in the last ordering period. Operations continue for one full lead time after that period, with a zero order in each of those final periods. The last permitted order arrives in the last operating period. Costs are recorded in every period. The objective excludes the first lead time’s worth of costs, which the paper says are determined by the initial pipeline and demand. It includes every period from the following period through the final delivery period, inclusive. The expectation covers demand and any random ordering decisions. The objective is the infimum over all rules with this information and timing. These conventions come from Section 2, physical pages 4–5.

## Where the source leaves a decision for implementation

The paper prints zero on-hand stock and an all-zero delivery schedule at **index zero**. Its operating equations and decisions start at **period one**. The general transition between these indices is unspecified. The paper describes orders and shipments as quantities of goods and leaves their algebraic domain and any integrality requirement implicit. Its later comparison of constant-order rules and its bound on the size of orders under one optimal rule leave the full policy choice in place.

## What the ten generated cases establish

In these synthetic cases delivery takes one period. Demand is equally likely to be zero or one specified positive quantity. An empty first operating state follows here from the paper’s additional statements. For its zero-rate rule the stationary inventory is zero, so inventory at period three is zero almost surely. Any positive stock available after receipt would survive a zero-demand period with positive probability. Applying this observation at periods two and one shows that the zero-rate rule opens empty. Its first-period cost is consequently the lost-sales penalty on all of first-period demand. The paper makes this cost policy-independent. On a zero-demand first period every rule must therefore incur zero holding cost. Independence and the positive holding charge imply that both the opening stock and first delivery vanish almost surely. This argument retains the printed index-zero conditions. Its premises occur on physical pages 5, 6, and 8.

Choose the order using only the current inventory, outstanding shipment and time. A certificate of optimality must cover the full nonnegative continuous order domain. Report the policy and the expected sum of holding and lost-sales costs from the stated first operating state, including the post-ordering lead-time period.
