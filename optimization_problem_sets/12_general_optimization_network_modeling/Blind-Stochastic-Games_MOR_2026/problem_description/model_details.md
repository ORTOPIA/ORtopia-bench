# Exact uniform value of an ergodic blind stochastic game

## Scenario and decisions

Two players repeatedly act on a system whose state is hidden from both of them. Player 1 seeks to maximize the expected average stage reward. Player 2 seeks to minimize that same quantity. At each stage, both players know the initial state distribution and the ordered record of both players’ past actions. They select their current actions simultaneously. Neither observes the current action of the other player before choosing, the realized state, the realized reward, or any other signal about the environment.

An inaccessible machine illustrates the information structure in the one-player case. An operator can wait, perform basic maintenance, or make a critical repair without seeing the machine’s actual condition or the reward produced by the action. In the two-player model, both actions enter the transition and reward data. A singleton action set for Player 2 represents the one-player case.

## Sets and indices

- `\mathcal K` is the finite nonempty set of hidden states. Its enumeration is shared by state vectors and by the rows and columns of the transition matrices. The indices `k` and `\bar k` denote current states or rows being compared. The index `k'` denotes a successor state or column.
- `\mathcal I` and `\mathcal J` are the finite nonempty action sets of Players 1 and 2, indexed by `i` and `j`, respectively.
- `\mathcal C` denotes a generic finite set. `\Delta(\mathcal C)` consists of all distributions on that set, with each coordinate between zero and one inclusive and all coordinates together totaling one.
- `\mathbb N^*` denotes the positive integers. The stage index is `m`, the payoff horizon is `N`, and the number of matrices in a forward product is `n`. For a given length `n`, `[1..n]` indexes the positions from the first through the last action pair.
- `\mathcal H_m` is the set of all ordered histories before stage `m`. The random public history is `H_m`, and `h_m` denotes a particular history in that set. Each history contains one action pair per preceding stage. The sole history before stage one is empty.
- `\Sigma` and `\Pi` are the full spaces of behavioral strategies for Players 1 and 2, respectively. Each strategy assigns a separate probability distribution to every history at every stage.
- `\Omega` is the space of infinite plays, each consisting of one state and both actions per stage starting at stage one.

## Fixed inputs and derived data

The game `\Gamma` consists of `\mathcal K`, `\mathcal I`, `\mathcal J`, the transition kernel `p`, and the reward table `g`. The initial belief `b_1` is supplied separately. `\Gamma(b_1)` denotes play from that belief. Each of the three sets has distinct identifiers, and its enumeration determines the order of its entries in the input tables.

The kernel `p` is indexed by `k`, `i`, `j`, and `k'` in that order. The coordinate `p(k'\mid k,i,j)` is the probability of successor state `k'` given state `k` and the two specified actions. The reward table `g` is indexed by `k`, `i`, and `j` in that order. The belief `b_1` has one probability per state in enumeration order. Zero probabilities are permitted in both the kernel and the belief.

For every `i` in `\mathcal I` and `j` in `\mathcal J`, derive `P(i,j)` by placing the matching kernel probability in row `k` and column `k'` for every pair of states in `\mathcal K`. The matrices use exactly the kernel entries. Each is row-stochastic. An optional exact comparison takes a threshold `x` between zero and one inclusive.

## Decision variables and witnesses

- `\sigma` in `\Sigma` is Player 1’s behavioral strategy. At each `h_m` in `\mathcal H_m`, the coordinate `\sigma(i\mid h_m)` is the probability assigned to action `i` in `\mathcal I`.
- `\pi` in `\Pi` is Player 2’s behavioral strategy. At each `h_m` in `\mathcal H_m`, the coordinate `\pi(j\mid h_m)` is the probability assigned to action `j` in `\mathcal J`.
- `\sigma^*` in `\Sigma` and `\pi^*` in `\Pi` are the strategies that witness the uniform guarantees for a given `b_1` and positive tolerance `\varepsilon`. Their domains are the same as those of the respective players’ other strategies.

All strategy coordinates are real probabilities between zero and one inclusive. A probability of one selects an action deterministically. A singleton action set forces its sole action probability to be one at every history. The unbounded set of stages gives a countably infinite collection of history-indexed coordinates for each strategy pair. The realized state `K_m`, actions `I_m` and `J_m`, and reward `G_m` are random quantities generated during play. The value map `v` is determined by the game and the uniform guarantees.

## Objective

Determine the exact uniform value `v(b_1)` of the original two-player game. For every positive horizon `N`, first define the payoff `\gamma_N^{b_1}` for each strategy pair using the expected average reward over the first `N` stages. To obtain `v_N(b_1)`, take, for each `\sigma` in `\Sigma`, the minimum payoff over `\pi` in `\Pi`, and then take the maximum of those minima over `\Sigma`. The same value is obtained by taking, for each `\pi` in `\Pi`, the maximum payoff over `\sigma` in `\Sigma`, and then taking the minimum of those maxima over `\Pi`. These operators compare full strategies in the finite-horizon payoff game. The stage actions are simultaneous.

For every admissible game, `v` exists on `\Delta(\mathcal K)` and takes values between zero and one inclusive. As `N` tends to infinity, `v_N(b_1)` converges to `v(b_1)`. The two uniform guarantees require a single pair of strategies to work for all sufficiently large horizons at each given initial belief and positive tolerance. For a fixed admissible `\Gamma`, every pair of initial beliefs `b_1` and `b'_1` in `\Delta(\mathcal K)` gives the same uniform value.

## Constraint families

### Transition distributions

For each `k` in `\mathcal K`, `i` in `\mathcal I`, and `j` in `\mathcal J`, the entries of `p` indexed by `k'` across `\mathcal K` form a distribution in `\Delta(\mathcal K)`. Every entry lies between zero and one inclusive, and the entries for those fixed indices total one. This specifies the successor law for every state and action pair.

### Reward bounds

For each `k` in `\mathcal K`, `i` in `\mathcal I`, and `j` in `\mathcal J`, the reward specified by `g` lies between zero and one inclusive. Both players evaluate the same reward table.

### Initial state law

The supplied `b_1` belongs to `\Delta(\mathcal K)`. The probability of drawing `K_1` at each `k` in `\mathcal K` is the corresponding coordinate of `b_1`. Both players know this distribution, while the draw is hidden.

### Public histories and observation rule

For every positive stage `m`, `H_m` records the realized pairs of actions from the first stage through the stage immediately before `m`, in order. The set `\mathcal H_m` contains every sequence of that length drawn from pairs of actions in `\mathcal I` and `\mathcal J`, with only the empty sequence at the first stage. Given the known `b_1`, each player uses this public history and their behavioral randomization to choose `I_m` or `J_m` simultaneously. Past actions of both players are observable. States, rewards, and all other information about the environment are hidden from both players.

### Player 1 strategy domain

Each of `\sigma` and `\sigma^*` belongs to `\Sigma`. At every positive stage `m` and every `h_m` in `\mathcal H_m`, the strategy assigns a distribution in `\Delta(\mathcal I)`. Each action probability lies between zero and one inclusive, and the probabilities across all `i` in `\mathcal I` total one at that history. This assignment is required even at a history that a specified strategy pair reaches with probability zero.

### Player 2 strategy domain

Each of `\pi` and `\pi^*` belongs to `\Pi`. At every positive stage `m` and every `h_m` in `\mathcal H_m`, the strategy assigns a distribution in `\Delta(\mathcal J)`. Each action probability lies between zero and one inclusive, and the probabilities across all `j` in `\mathcal J` total one at that history. This assignment is required even at a history that a specified strategy pair reaches with probability zero.

### Stage transitions

At every positive stage `m`, after the joint action, draw `K_{m+1}` from the distribution in `p` indexed by the realized `K_m`, `I_m`, and `J_m`. Every successor in `\mathcal K` has the probability given by its entry in that row.

### Stage rewards

At every positive stage `m`, the realized reward `G_m` is the entry of `g` indexed by the current state `K_m` and the simultaneous actions `I_m` and `J_m`. The reward enters the payoff and remains unobserved by both players.

### Induced history law

For each `b_1` and each pair `\sigma` in `\Sigma` and `\pi` in `\Pi`, the induced law on `\Omega` is `\mathbb P_{\sigma,\pi}^{b_1}`, and its expectation is `\mathbb E_{\sigma,\pi}^{b_1}`. At any public history the joint action kernel uses the product of the probabilities assigned by the two strategies to the two actions at that history.

For every positive `N` and `h_N` in `\mathcal H_N`, compute the probability that `H_N` is that history by multiplying both players’ action probabilities at each recorded stage, from the first stage through the stage immediately before `N`. Use the recorded actions `i_m` and `j_m` and their preceding prefix `h_m` at each stage. At `N` equal to one, the empty product is one. A zero factor gives the history probability zero.

For a specified trajectory through the first `N` action pairs and their successor states, take the mass given by `b_1` to the specified first state. Multiply it by both behavioral action probabilities and the specified successor probability from `p` at each of the `N` stages. This gives the joint trajectory probability. Summing over the hidden states yields the public history law. Payoffs can be evaluated from these trajectory masses without conditioning on any history of probability zero.

### Finite-horizon payoff

For every positive `N` and every `\sigma` in `\Sigma` and `\pi` in `\Pi`, take the arithmetic mean of the realized `G_m` over stages one through `N`, with each stage given equal weight. The payoff `\gamma_N^{b_1}` for that pair is the expectation of this mean under `\mathbb P_{\sigma,\pi}^{b_1}`. The payoff, and hence `v_N(b_1)`, lies between zero and one inclusive.

### Uniform lower guarantee

For every `b_1` in `\Delta(\mathcal K)` and every strictly positive `\varepsilon`, there must exist a pair `\sigma^*` in `\Sigma` and `\pi^*` in `\Pi` and a common positive integer cutoff `\bar n` for the two uniform guarantees. These witnesses may depend on `b_1` and `\varepsilon`. For every positive horizon `N` at least as large as `\bar n` and every opposing `\pi` in `\Pi`, the payoff `\gamma_N^{b_1}` from `\sigma^*` against `\pi` must be at least `v(b_1)` reduced by `\varepsilon`. Player 1 therefore secures this lower bound with the same strategy at every qualifying horizon.

### Uniform upper guarantee

Use the same `b_1`, `\varepsilon`, pair `\sigma^*` and `\pi^*`, and common cutoff `\bar n` as in the lower guarantee. For every positive horizon `N` at least as large as `\bar n` and every opposing `\sigma` in `\Sigma`, the payoff `\gamma_N^{b_1}` from `\sigma` against `\pi^*` must be at most `v(b_1)` increased by `\varepsilon`. Player 2 therefore secures this upper bound with the same strategy at every qualifying horizon. The exact model leaves the horizon unbounded and quantifies over every positive tolerance.

### Forward products

For every positive `n` and every ordered sequence `a^n` of `n` joint actions, write `a_m` for the joint action at position `m` in `[1..n]`, with components `i_m` and `j_m`. Its matrix `P(a_m)` is the derived `P(i_m,j_m)`. Form `T^n(a^n)` by multiplying these matrices from left to right in temporal order, beginning with the first joint action. When the sequence is clear, the product is denoted by `T^n`. It is row-stochastic, with entry `t^n_{k,k'}` at row `k` and column `k'` in the state enumeration.

### Coefficient of ergodicity

For any stochastic matrix `P` on `\mathcal K`, each entry is nonnegative and each row totals one. To compute `\tau_1(P)`, take each pair of rows `k` and `\bar k` in `\mathcal K`. For that pair, sum the absolute differences of their entries over every column `k'` in state enumeration order. Take the largest of these sums and halve it. This measures the greatest separation between any two row distributions.

The coefficient `\tau_1` is continuous on the set of these stochastic matrices and lies between zero and one inclusive. It is zero exactly when `P` is stable, meaning every row is the same distribution `b` in `\Delta(\mathcal K)`. This representation repeats the common row `b^\top` at each coordinate of the all-ones vector `\mathbf 1` indexed by the states. For any two stochastic matrices `P` and `Q` on `\mathcal K`, the coefficient of their product is at most the product of their two coefficients.

### Uniform ergodicity of the fixed data

For every strictly positive `\varepsilon`, some integer `n_0` must work for every positive length `n` at least as large as `n_0` and every word `a^n` of that length. For each such word, the coefficient `\tau_1` of `T^n(a^n)` must be at most `\varepsilon`. The cutoff is common to all words and is separate from the payoff cutoff `\bar n`. This requirement applies to the fixed transition data and covers all action words, including those given zero probability by a particular strategy pair. Every public history remains in the strategy domain.

Along a fixed infinite sequence of stochastic matrices, weak ergodicity means that for every `k`, `\bar k`, and `k'` in `\mathcal K`, the difference between the two forward-product entries in rows `k` and `\bar k` at column `k'` tends to zero. Equivalently, the coefficient of the forward products tends to zero. Individual entries need not converge.

An exact equivalent input check looks for a positive length `L` at which the maximum coefficient across all words of that length is strictly below one. The uniform condition implies this by taking tolerance one half. Conversely, the coefficient of any longer product is bounded by multiplying one copy of that maximum for each full block of length `L`. A remaining shorter block has coefficient at most one. Thus the bound tends uniformly to zero. If the maximum at length `L` is zero, every product of length at least `L` has coefficient zero.

For exact encoded data, this check can be implemented with a finite graph of disjoint pairs of row supports. Two rows have coefficient contribution one exactly when they share no positive column. Begin with all pairs of distinct singleton state supports. For each joint action, advance each support to the union of its strictly positive successors and retain edges whose resulting supports remain disjoint. Once the two supports intersect, they continue to intersect under any common suffix, since a shared state has at least one successor. A reachable directed cycle exists exactly when arbitrarily long words with coefficient one exist. Accept the transition data if there is no such cycle. This includes a one-state game, for which there are no distinct singleton pairs.

### Exact threshold query

When an exact comparison is requested, take `x` in the closed interval from zero to one. Report whether `v(b_1)` is strictly greater than `x` or at most `x`. An exact tie belongs to the second answer. The threshold specifies a question about the value and leaves the strategy domains and payoffs unchanged.

### Reduction block payoff

This rule applies only to the optional audit of the one-player hardness reduction. The original automaton has a finite nonempty state set `\mathcal K`, a finite symbol set `\mathcal I`, a transition kernel `p` with one successor distribution per original state and symbol, and an initial state `k_1` in the original state set. Its accepting set `\mathcal B` consists of distinct original states that are nonabsorbing and may be empty. An original state is absorbing if its self-transition probability is one under every original action. The initial belief `\delta_{k_1}` gives unit mass to `k_1` and zero to every other state.

The augmented game has exactly one additional state `\hat k` and exactly one additional Player 1 action `\mathrm{Restart}`. Its `\mathcal J` is a singleton, and its `b_1` is `\delta_{k_1}`. The common leak probability `\theta` is strictly between zero and one. For every original action and original current state, assign probability `\theta` to `\hat k`. For every original successor state, multiply its original transition probability by the fraction remaining after subtracting `\theta` from one. Under each original action, `\hat k` is absorbing. Under `\mathrm{Restart}`, every state moves to `k_1` with probability one.

The word `w` is a finite ordered list of original symbols, with repeats and the empty word permitted. Its length is `N` for this audit. Append `\mathrm{Restart}` to obtain a block of one stage more than that word length. To construct `q_w`, start the original automaton at `\delta_{k_1}`, advance the row distribution by right-multiplying the original action matrices in word order, and add the final probabilities over `\mathcal B`. For the empty word use the initial distribution itself. Thus `q_w` lies between zero and one inclusive.

The derived mass `s` remaining in the original states just before restart is found by starting at one and multiplying by the retained fraction once per action in `w`. It is strictly positive and at most one. The accepting mass in the augmented game is the product of `s` and `q_w`. The remaining mass is at `\hat k`. For the empty word, `s` is one.

For each of the first `N` stages, check that `G_m` is one half in every state carrying positive mass at that stage. The restart reward is one half at `\hat k`, one in `\mathcal B`, and zero in all other original states. To compute the expected block average for the strategy `\sigma` playing this block from `\delta_{k_1}`, add the word-stage rewards and the expected restart reward, then divide by the total number of stages in the block. The expected restart reward consists of half the mass at `\hat k` plus all of the accepting mass. Equivalently, the block average differs from one half by the deviation of `q_w` from one half multiplied by the strictly positive coefficient obtained by dividing `s` by the block length. This division accounts for the restart reward contributing only one stage. The block average exceeds one half exactly when `q_w` exceeds one half. At equality the block average is one half. The empty word gives a block consisting of the restart stage alone.

## Computational scope and input representation

The exact threshold question is undecidable in general, already for Markov blind Markov decision processes. In that subclass Player 2 has no action choice and, for each `i` in `\mathcal I`, the matrix `P(i)` has at least one column whose entries are all strictly positive. The qualifying column may depend on `i`. The reduction uses one half as its exact threshold.

The separate approximation question is decidable. Given `x` in the closed interval from zero to one and a strictly positive approximation tolerance `\varepsilon`, distinguish a value strictly above `x` increased by `\varepsilon` from a value strictly below `x` reduced by `\varepsilon`. Either answer is permitted throughout the remaining gap, including its boundaries. The finite abstract game is used for this approximation task. The selected model is the original game with the exact uniform-value objective. A finite Gurobi formulation or an executable exact backend is unestablished for this model.

The exact encoded input uses `game` and `initial_belief`. An optional `decision` object supplies `x`, and an optional `reduction` object supplies the automaton data, leak probability, and word for the block audit. Read a numeric lexeme as its exact finite decimal. An exact rational object has exactly the integer fields `numerator` and `denominator`, with a strictly positive denominator. The encoded threshold and leak probability use that rational-object format. Compute the action matrices and, when requested, the word length, acceptance probability, original-state mass, and block coefficient from their declared input data. Any supplied duplicate must match the computed value exactly. This encoding covers rational inputs. The mathematical domains of the probabilities, rewards, beliefs, and thresholds are real.
