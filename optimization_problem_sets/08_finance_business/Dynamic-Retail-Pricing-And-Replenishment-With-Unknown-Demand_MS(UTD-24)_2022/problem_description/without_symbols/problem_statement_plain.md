# What should the retailer charge and how much stock should it receive?

A retailer chooses prices and replenishment quantities over a fixed number of periods. The initial net inventory, positive fixed ordering cost, positive unit purchase cost and end-of-period charges are known. The demand curve and noise distribution are initially unknown.

Any price from zero to one is allowed, including both endpoints. Mean demand decreases continuously in price, attaining its upper and lower bounds at zero and one respectively. Realized demand equals mean demand at the chosen price plus a zero-mean shock with a continuous distribution and a bounded density. At every allowed price demand is almost surely between a common strictly positive lower bound and a finite upper bound.

The demand curve belongs to a given parametric family with a known price feature map and unknown parameter. A given finite constant bounds the Euclidean norm of every feature vector. The distance between two feature vectors cannot exceed that constant times the absolute price difference. The absolute difference of the two mean demands cannot exceed the square of that constant times the absolute price difference.

At the start of each period the retailer observes net inventory and chooses the price and a target inventory at least as high as opening inventory. Decisions may depend only on initial inventory and past prices, targets and realized demands. The quantity purchased is the difference between the target and opening inventory. Orders arrive immediately, before demand is observed. Surplus carries forward as positive inventory and backlogs as negative inventory.

Revenue is the posted price times all realized demand. Profit deducts the purchase cost, a fixed fee for each positive order and the closing charge. The closing charge is a nonnegative convex function of closing net inventory. Its absolute change is bounded by the absolute inventory change times a fixed constant of at least one. All charges apply in the final period and there is no salvage payment. The retailer maximizes average expected profit over the selling horizon.

## Decisions and evaluation by instance

The small and medium instances use linear mean demand, independent uniform shocks and a closing cost equal to a base fee plus a charge on absolute net inventory. The policy specifies a single price, a regular inventory target and a final-period target. Use the regular target until the last period, then use the final target. Each target must cover every possible opening inventory. An order of zero incurs no fixed fee. The evaluator averages expected profits over the entire horizon, integrating over the uniform shocks. Mean demand is the baseline plus the price sensitivity times one minus the price. The shock interval extends one half-width on each side of zero.

The large instance uses a quadratic demand curve and mixture noise. Targets, prices and the threshold are integer multiples of 1/1024. Both targets must exceed the initial stock. Their absolute difference must be less than the cycle length times the public lower bound on demand per period. Choose a cycle length of one to eight periods, two inventory targets, a price schedule for each state and a demand threshold. Start in state zero and replenish only at cycle starts. The last demand in each cycle determines the next state, which is one exactly when demand exceeds the threshold. The final cycle ends at the horizon. The score is the certified lower bound on expected average profit.

For the empirical instance, specify prices and targets by period. After the first period, actions may also depend on which interval contains the previous demand. A demand at a cutoff belongs to the interval on its right.
