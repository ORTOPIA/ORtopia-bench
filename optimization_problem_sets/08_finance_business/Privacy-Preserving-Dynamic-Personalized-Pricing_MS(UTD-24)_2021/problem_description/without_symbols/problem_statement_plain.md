# Dynamic personalized pricing with private demand information

A retailer sells one product with unlimited inventory. Customer information is fixed before trading. At each visit the retailer observes the current customer's attributes, quotes a price from zero to one and only then sees whether the customer buys. The probability of purchase is the logistic function of the inner product of the feature vector and the true demand parameter. Both vectors have Euclidean norm at most one. The retailer cannot use the true parameter to set prices.

## Conditions on the pricing rule

Opening quotes are independent draws from the uniform distribution on the whole price interval. Later quotes use current customer information and private summaries of completed transactions. The first adaptive offer uses information through the last exploration period. No offer may use the current purchase outcome.

A common binary partition spans the horizon. The release for a prefix sums past feature outer products plus one symmetric Gaussian perturbation per aligned block in the binary expansion of the prefix length. A block shared between prefixes keeps its original noise. Entries on and above the diagonal are independent, with matching entries below the diagonal. The base noise level depends on the covariance budget and the horizon. The large instance doubles the noise standard deviation and projects the release onto the positive semidefinite cone before adding the ridge.

The initial matrix is the ridge times the identity. The initial estimate and number of fits are zero. Before an adaptive offer the matrix proposed from the previous release plus the ridge replaces the accepted matrix exactly when its determinant strictly exceeds twice the last accepted determinant and the number of fits remains below the cap. Both conditions must hold for a new estimate. Otherwise the accepted state stays unchanged.

The new estimate minimizes the negative logistic log likelihood of all earlier purchases and nonpurchases plus a quadratic penalty and a Gaussian linear perturbation, over a ball of radius two. Each fit has a fresh perturbation fixed throughout that fit. The instance budgets and estimate cap determine the penalties and noise scales.

The score of a price is the price times the fitted purchase probability, plus the optimism coefficient times the square root of the feature's quadratic form under the inverse accepted matrix. Cap the score at one. Each adaptive quote must be the largest price attaining the maximum score. Features are evaluated for the candidate price. When a single customer's record changes, the privacy condition applies to the distribution of subsequent public offers with the same exploration draws. The covariance and estimation privacy budgets add component by component.

## Small I003

There are 24 periods including four exploration periods. The scalar feature is half of one plus the given context. The true demand parameter is supplied for evaluation. The decision consists of the complete first replication's price trajectory with the registered exploration draws.

The input field `random_seed` determines four independent streams. For replication 1, the exploration stream key is the ASCII string `{random_seed}/explore/1`, with the decimal seed replacing the entire placeholder and no spaces or newline. Its SHA-256 digest, interpreted as an unsigned big-endian integer, is the integer seed for Python’s `random.Random` (MT19937). The first `T0` successive 53-bit uniform values from `random()` are the exploration prices in chronological order. The independent keys for purchases, covariance noise and fit noise replace `explore` with `purchase`, `cov` and `mle`, respectively. These use `random()` for purchase uniforms and `gauss` for centered Gaussian draws at the stated scales.

## Medium I004

There are 67,108,871 customers, including 67,108,864 in exploration. Two adjacent coordinates in a catalogue of 10,301 have weights four fifths and three fifths. All other weights are zero. The first coordinate advances one position per customer from the beginning of the catalogue, wrapping around at the end. The true demand parameter is the normalized standard normal vector from the instance's parameter stream. The decisions specify the exploration stream and each adaptive quote.

The input seed is split into unsigned 32-bit words `lo` and `hi` in low-to-high order. For stream number `s`, the NumPy `SeedSequence` is `[lo, hi, s, 0, 0, 0, 0]`, with generator `PCG64DXSM`. Stream 1 supplies the first `T0` double-precision uniform draws from `Generator.random` in customer order. Stream 2 supplies independent purchase uniforms. The true parameter is the first `d` draws of `Generator.standard_normal` from stream 4, normalized to unit Euclidean length. The exploration stream may be identified by its original seed and length without listing all draws.

Both of these tasks minimize expected regret. This is the expected revenue of a seller who knows demand and can price freely in every period less the expected revenue of the prescribed pricing rule. The expectation covers exploration, purchases and privacy noise.

## Large H001

There are 1,012,041 customers, including 4,096 in exploration. There are four attributes, a ridge of 400, an optimism coefficient of one half and at most 15 estimates. Demand now varies with the offered price. Each public customer row gives a shift, switch position, bias, three attributes and a sensitivity. The first six upper price ticks are 88, 130, 160, 185, 212 and 235, each increased by that customer's shift. The final upper tick is 256. Divide ticks by 256 for prices. Each band includes its upper endpoint and the first starts at zero.

Number the bands from zero through six. The first feature numerator is 38 plus bias, less three times the band number and less sensitivity times the positive part of the band number minus the switch position plus one. Clip this component between minus 49 and 49. The second numerator is the first attribute plus twice the difference between the band number and three. The third is the second attribute plus the remainder of the squared band number plus one upon division by seven, less three. The last is the third attribute plus the remainder of twice the band number plus one upon division by five, less two. Divide all four numerators by 64.

For each adaptive customer, keep a nonempty set of eligible upper endpoints covering every possible quote under the prescribed rule. An endpoint is excluded initially if a higher one satisfies the following strict inequality. Let the root be the integer part of the square root of the ridge. Multiply twice that root by 64 and by the increase in price ticks. The product must exceed nine times the sum of 256 and the lower price tick times the root, multiplied by the Euclidean distance between the two feature numerator vectors. For the first six bands, zero means no further exclusion. An odd depth from 5 to 255 claims that an initially eligible endpoint can be excluded using an interval cover of the fitted inner product between minus two and two. The claim must hold across the radius-two ball and all accepted matrices bounded below by the ridge times the identity. Every region must have a competing endpoint with a higher capped score or an equal score at a higher price.

Maximize the guaranteed expected revenue over valid exclusions. During exploration each band's contribution is half the difference of the squared endpoint prices times that band's purchase probability. Thereafter each customer contributes the lowest expected revenue among retained endpoints. The public input supports validation of exclusions. Numerical evaluation requires the simulator's private demand parameter.
