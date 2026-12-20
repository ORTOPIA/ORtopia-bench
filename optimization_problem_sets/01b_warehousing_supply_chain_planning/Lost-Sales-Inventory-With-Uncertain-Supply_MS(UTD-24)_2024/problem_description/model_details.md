Replenishing a retailer when deliveries and sales are censored

A retailer sells one product and reviews stock at the start of each period. It opens the planning horizon with empty shelves and no outstanding orders. The manager checks the stock and the quantities due to arrive, then receives the shipment ordered a fixed positive number of periods earlier. Seeing how much actually arrived, the manager orders for delivery after the same lead time. Customers arrive after that decision. They buy up to the stock available. Customers who cannot be served leave, and the store records sales without a count of how much additional demand it missed.

The manager needs a rule for ordering throughout the horizon that minimizes the expected total cost. The store pays a known holding charge on every unit left at the end of each period and a known penalty on every unit of demand lost. An order can use the history of stock, outstanding orders and deliveries through the current shipment. The manager knows how the supplier fulfills an order, while the demand and supply-input distributions are unknown. An order that arrives in full may reveal only that the supplier had enough capacity. The store also knows an upper bound on the best long-run constant order at which mean delivery is strictly below mean demand. This bound sets the range of quantities studied by the learning rule.

Demand is independent and identically distributed across periods, as is the random supply input.

The prescribed learning rule starts with evenly spaced candidate orders from zero to the known upper bound on the optimal constant order. It orders the largest surviving quantity throughout each epoch. When that order reaches the store, its delivery tells the manager what each smaller candidate would have received. The manager tracks the stock those candidates would have carried and uses deliveries and beginning stock after burn-in to score them. It retains candidates within the specified inclusive allowance of the lowest score.

Regret is the policy’s expected total cost over the horizon less the number of periods multiplied by the long-run average cost of the best constant order.
