# What should the retailer charge and how much stock should it receive?

A retailer chooses prices and replenishment quantities over a fixed number of periods. The initial net inventory, positive fixed ordering cost, positive unit purchase cost and end-of-period charges are known. The demand curve and noise distribution are initially unknown.

Any price from zero to one is allowed, including both endpoints. Mean demand decreases continuously in price, attaining its upper and lower bounds at zero and one respectively. Realized demand equals mean demand at the chosen price plus a zero-mean shock with a continuous distribution and a bounded density. At every allowed price demand is almost surely between a common strictly positive lower bound and a finite upper bound.

The demand curve belongs to a given parametric family with a known price feature map and unknown parameter. A given finite constant bounds the Euclidean norm of every feature vector. The distance between two feature vectors cannot exceed that constant times the absolute price difference. The absolute difference of the two mean demands cannot exceed the square of that constant times the absolute price difference.

At the start of each period the retailer observes net inventory and chooses the price and a target inventory at least as high as opening inventory. Decisions may depend only on initial inventory and past prices, targets and realized demands. The quantity purchased is the difference between the target and opening inventory. Orders arrive immediately, before demand is observed. Surplus carries forward as positive inventory and backlogs as negative inventory.

Revenue is the posted price times all realized demand. Profit deducts the purchase cost, a fixed fee for each positive order and the closing charge. The closing charge is a nonnegative convex function of closing net inventory. Its absolute change is bounded by the absolute inventory change times a fixed constant of at least one. All charges apply in the final period and there is no salvage payment. The retailer maximizes average expected profit over the selling horizon.
