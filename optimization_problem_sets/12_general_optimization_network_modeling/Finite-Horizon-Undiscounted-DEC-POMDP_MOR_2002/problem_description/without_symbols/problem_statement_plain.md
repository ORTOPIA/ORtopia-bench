# Finite-horizon undiscounted DEC-POMDP

## Setting and policy choice

A team of at least two agents cooperates to control a stochastic system in discrete time. For example, robots at different worksites act on their own sensor readings, while their combined actions determine how the system evolves and what reward the team earns. A planner who knows the instance data chooses all local policies before execution. The model follows the direct formulation in Section Four of *The Complexity of Decentralized Control of Markov Decision Processes*, including the paper’s extension from two agents to a team of any specified size of at least two.

Each agent’s local policy assigns exactly one action from its own action set to every finite ordered sequence of its own observations. These sequences include the unique empty history and all histories with zero probability. The agent’s own observation history is the sole input to its policy. In particular, neither the current state, other agents’ histories, nor a separate reward signal enters the policy. A given local history therefore calls for the same action across all current states and all histories of the other agents. The joint policy consists of all these local policies.

Only histories shorter than the horizon can affect the expected total reward. If every action set contains at least one action, any assignments for those histories extend to a full policy by choosing an arbitrary action from the relevant agent’s set for each longer history. If any action set is empty, there is no admissible joint policy because the corresponding agent must assign an action even to the empty history.

## Instance data

The system has a finite state set and a designated initial state in that set. The horizon is a positive integer giving both the number of action stages and the number of transitions that contribute rewards. It is strictly smaller than the number of states. Each agent has a finite action set and a finite observation alphabet. A joint action lists one action from each agent’s set in agent order. A joint observation lists one observation from each agent’s alphabet in the same order. The respective domains contain every such combination.

- For each origin state and joint action, the transition table gives a rational probability between zero and one, inclusive, for every destination state. The probabilities sum to one over all destinations for that origin and joint action.
- The reward table gives one rational team reward for each combination of origin state, joint action, and destination state. The reward can be positive, negative, or zero. An entry is supplied even when the transition probability is zero.
- For each combination of origin state, joint action, and destination state, the observation table gives a rational probability between zero and one, inclusive, for every joint observation. These probabilities sum to one over all joint observations for that combination. This requirement also applies to rows for transitions of probability zero, which contribute zero probability mass in the history recursion. The agents’ observations may be dependent. If the joint action domain is nonempty, the joint observation domain must also be nonempty for the row sums to equal one.

The two-agent decision instance lists the state set, the two action sets in agent order, the transition table, the reward table, the two observation alphabets in agent order, the observation table, the horizon, and the rational reward threshold, in that order. For a larger team, the action sets and observation alphabets occupy the corresponding positions in agent order. The instance also designates the initial state. The threshold is supplied only for the associated decision inquiry.

## Order of events

The system starts in the designated initial state with an empty observation history for every agent. At each action stage, every agent selects the action prescribed by its local policy for its current history. That history contains one observation for each transition already completed. The system then draws a destination from the transition probabilities for the current state and joint action, and the team earns the reward for that origin, joint action, and destination. Given those same three inputs, the system draws the full observation tuple from the observation table. Each agent receives only its own observation and appends it to its history for the next action, if one remains.

At the last action, each history contains one fewer observation than the number of action stages. The final transition supplies the last reward and generates the last observations. Its destination is governed solely by the transition law for its origin state and joint action. The process then ends.

## History probabilities and objective

Fix a joint policy and any starting state in the state set. Track the joint probability that the system is in a particular state and that the agents have a particular tuple of observation histories of the same length. Initially, the tuple of empty histories has probability one together with the starting state and probability zero together with every other state.

For any common history length and any choice of one observation to append to each history, compute the joint probability of the extended histories and a specified destination by adding the contributions from every possible predecessor state. Each contribution is the product of the joint probability of the predecessor state and the original histories, the transition probability to the specified destination under the joint action prescribed for those histories, and the observation probability of the complete appended tuple for that predecessor, joint action, and destination. This calculation includes histories with zero probability. Applying it at every stage also gives the joint probabilities after the final transition.

For each starting state, calculate the expected total reward by adding contributions over all tuples of equal-length histories shorter than the horizon, all current states, and all destinations. Each contribution is the product of the joint probability of the histories and current state, the probability of the transition to the destination under the prescribed joint action, and the team reward for that same transition and joint action. For the immediate reward, summing over all observations that the transition generates contributes a factor of one because each observation row sums to one. If another action remains, those observations affect later actions through the extended histories.

Choose an admissible joint policy that maximizes the expected sum of team rewards from the designated initial state, from the first transition through the final transition. Each transition reward has weight one, and these rewards constitute the entire objective.

## Associated decision inquiry and jointly observable special case

The associated decentralized partially observable decision problem asks whether there is an admissible joint policy whose expected total reward from the designated initial state is at least the supplied rational threshold.

The general model allows any observation table satisfying the stated conditions. For two agents, the jointly observable DEC-MDP special case requires a rule that assigns one state to each pair of observations. Whenever a pair has a positive entry in the observation table, the rule must assign it the destination state of that entry. Thus all positive entries for the same pair must identify the same destination across every origin state and joint action, including rows whose transition probability is zero. A pair with no positive entry in the observation table may be assigned any state in the state set. The associated decision problem for a jointly observable team of the specified size is the decentralized Markov decision problem for that number of agents.
