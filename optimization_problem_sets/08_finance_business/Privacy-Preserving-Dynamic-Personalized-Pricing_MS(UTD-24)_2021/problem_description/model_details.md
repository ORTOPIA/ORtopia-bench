# Pricing inputs and evaluation

## Small I003

Use the scalar contexts in their given order. The first replication has index 1. Its exploration stream is the sequence of uniform draws from Python's MT19937 integer-seed convention. The seed is the SHA-256 digest of the ASCII string `{random_seed}/explore/1`, with the decimal input seed substituted, interpreted as an unsigned big-endian integer. Each uniform draw uses 53 random bits. The independent streams for purchases, covariance releases and estimate perturbations use the names `purchase`, `cov` and `mle` in place of `explore`. Expected regret averages over randomness. It is distinct from the revenue on the first path.

## Medium I004

The first active coordinate of customer one is coordinate zero. Streams use PCG64DXSM with the seed sequence consisting of the low and high 32-bit words of the input seed, the stream number and four zero words. Stream 1 supplies uniform exploration offers, stream 2 supplies purchase uniforms and stream 4 supplies the independent standard normals for the true demand parameter. The parameter is normalized to unit Euclidean norm. Its use is confined to demand and revenue evaluation. Expected regret uses the same unrestricted informed-seller benchmark as in the small instance.

## Large H001

The public customer columns in `data.npz` are `shift`, `switch`, `bias`, `x1`, `x2`, `x3`, `sensitivity`. Each has one entry per period. The pricing conditions use the feature of each candidate band and the positive semidefinite projection of the noisy release. Every accepted matrix is bounded below by the ridge times the identity.

The six depth arrays correspond to the first six bands. Each has one entry per adaptive customer, in time order, starting immediately after exploration. A nonzero depth certifies that the corresponding initially eligible endpoint cannot be selected under the capped score and highest-price tie convention. The band exclusions determine the lower bound on expected revenue across all histories. Public records permit feasibility checks of these claims. The demand parameter for numerical scoring is private.
