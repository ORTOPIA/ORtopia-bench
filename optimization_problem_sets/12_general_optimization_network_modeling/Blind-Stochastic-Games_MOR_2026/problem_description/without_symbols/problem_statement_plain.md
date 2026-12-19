# Exact uniform value of an ergodic blind stochastic game

Two players repeatedly make operating decisions for a system whose actual condition is hidden from both of them. Player One seeks to maximize the expected average stage reward, and Player Two seeks to minimize that same quantity. Before each stage, both players know the initial state distribution and the complete chronological record of their past action pairs. They choose their current actions simultaneously. Neither player observes the realized states, the realized rewards, or any other signal about the system.

## Game data and stage dynamics

The set of hidden states and each player’s set of available actions are finite and nonempty. If Player Two has only one available action, the game is a one-player problem. A probability distribution on a finite set assigns each member a real probability between zero and one, inclusive, and all probabilities sum to one.

For each combination of a current state and an action from each player, the transition data specify a probability distribution over successor states, and the reward table gives a stage reward between zero and one, inclusive. For each action pair, arrange the successor probabilities in a matrix, with current states indexing the rows and successor states indexing the columns. Use the same state order for rows and columns. Each entry is the probability of moving from its row state to its column state under that action pair. The entries are nonnegative, and each row sums to one.

Draw the initial state from the supplied initial state distribution, called the initial belief. The initial belief and the successor distributions may assign zero probability to some states. At each stage, the current state and the two chosen actions determine the stage reward. The next state is then drawn from the corresponding successor distribution. The action pair becomes public for subsequent stages.

## Behavioral strategies and play probabilities

The public history before a stage consists of the earlier action pairs in chronological order. Before the first stage, the only public history is the empty record. A behavioral strategy assigns a probability distribution over the player’s own actions to every finite public history, including the empty record and histories that a given strategy pair reaches with probability zero. At each history the action probabilities sum to one. Individual actions may have probability zero, and a player with a single available action assigns it probability one at every history.

At each public history, the probability of a particular action pair is the product of the two players’ probabilities for their respective actions at that history. Together, these action probabilities, the initial belief, and the transition probabilities define a probability law on infinite sequences of stage states and action pairs. For a specified finite trajectory through any positive number of stages and their successor states, start with the probability of its specified initial state. At each stage, multiply by the probability of the specified action pair at the preceding history and by the probability of the specified successor state given the specified current state and action pair.

The probability of a public history is the product of the probabilities of its recorded action pairs, with each probability evaluated at the history preceding that pair. The empty record has probability one. If any factor is zero, the record has probability zero. Strategies still prescribe action probabilities at those histories, and trajectory probabilities suffice to evaluate the payoff.

## Ergodicity of the transition data

For every positive length and every ordered sequence of action pairs of that length, multiply the corresponding transition matrices in chronological order, with the earliest matrix on the left. The resulting forward product has nonnegative entries and rows that sum to one. Its entry in a given row and column is the probability of ending in the column state when starting in the row state and following that action sequence.

For any matrix with nonnegative entries and rows that sum to one, compare two rows by summing the absolute differences between their entries over all columns. The ergodicity coefficient is half the largest such sum over all choices of two rows. It is continuous on this set of matrices and lies between zero and one, inclusive. It equals zero exactly when every row contains the same probability distribution. The coefficient of the product of two such matrices is at most the product of their individual coefficients.

The transition data are admissible if, for every positive tolerance, there is an integer length cutoff such that the coefficient of the forward product is at most that tolerance for every sequence whose positive length is at least the cutoff. A single cutoff applies to all such sequences, including those that occur with probability zero under a particular strategy pair. Every public history remains in the strategy domain.

Along a fixed infinite action sequence, weak ergodicity means that the difference between any two rows in any given column of the forward product tends to zero as the product length grows. Equivalently, the ergodicity coefficient tends to zero. Individual entries of the forward products may fail to converge.

## Payoff and exact uniform value

For any positive integer evaluation horizon and any strategy pair, average the rewards over the stages in that horizon with equal weights, then take the expectation under the induced play law. The finite-horizon value can be obtained by taking, for each strategy of Player One, the minimum expected payoff over Player Two’s strategies and then taking the maximum of those minima. It is also obtained by taking, for each strategy of Player Two, the maximum expected payoff over Player One’s strategies and then taking the minimum of those maxima.

The target is the exact uniform value for the supplied initial belief. It assigns a number between zero and one, inclusive, to each initial belief. For every initial belief and every positive payoff tolerance, there must be one strategy for each player and a common positive integer horizon cutoff. At every horizon at least as long as the cutoff, Player One’s chosen strategy must guarantee an expected payoff at least as large as the uniform value diminished by the tolerance against every strategy of Player Two. At every such horizon, Player Two’s chosen strategy must guarantee an expected payoff at most as large as the uniform value increased by the tolerance against every strategy of Player One. The same pair of strategies must give both guarantees at all those horizons. The pair and horizon cutoff may depend on the initial belief and the payoff tolerance. The horizon cutoff is quantified separately from the length cutoff for ergodicity.

Every admissible game has a uniform value. The finite-horizon values converge to it as the horizon tends to infinity, and it is the same for every initial belief in that game.

For an exact threshold comparison, the input is a threshold between zero and one, inclusive. The question is whether the uniform value is strictly above the threshold or at or below it. Equality belongs to the second outcome. This exact question is undecidable in general, even in the one-player Markov subclass in which each action’s transition matrix has a column whose entries are all strictly positive. The qualifying column may vary by action.

The separate approximation question is decidable. Given a threshold between zero and one, inclusive, and a positive tolerance, distinguish a uniform value strictly above the threshold increased by the tolerance from a uniform value strictly below the threshold diminished by the tolerance. Either answer is allowed throughout the intervening interval, including both endpoints.
