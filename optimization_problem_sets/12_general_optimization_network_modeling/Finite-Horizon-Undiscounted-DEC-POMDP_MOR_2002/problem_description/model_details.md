# Finite-horizon undiscounted DEC-POMDP

## Scenario and decision timing

A team of cooperating agents controls a stochastic system in discrete time. For example, distributed robots may act on different local sensor readings while their combined actions determine how the system evolves and what reward the team earns. A team planner is given the instance data and chooses one deterministic local policy per agent before execution. Each agent then executes its policy using only its own ordered observation history. The current state, other agents’ histories, and any separate reward signal are outside the local policy’s information.

The system starts in `s_0`, and all agents first act with empty histories `\epsilon`. At each action stage `t`, each agent selects its action from its history of length `t`. Given the current state and joint action, the system draws the destination using `P`, and the team earns the transition reward given by `R`. The system draws the full observation tuple using `O` for that origin, joint action, and destination. Each agent receives its own component and appends it to its history before the next action. The last action uses histories of length one less than `T`. The `T`th transition supplies the last reward and ends the decision process. The final destination is governed by the transition distribution, and the objective consists entirely of the rewards on the `T` transitions.

## Sets and indices

- `m` is the integer number of agents, at least two. The agent index `i` runs from one through `m`. The two-agent case uses the same rules with two local components.
- `S` is the finite set of system states. The indices `s`, `q`, and `s'` all range over `S`. In policy evaluation, `s` is the starting state, `q` is the state immediately before the transition being evaluated, and `s'` is its destination. The distinguished initial state `s_0` belongs to `S`.
- `A_i` is agent `i`’s finite action set. A joint action consists of one component `a_i` from `A_i` for each agent, in agent order. The joint action domain contains every such tuple.
- `\Omega_i` is agent `i`’s finite observation alphabet. A joint observation contains one component `o_i` from `\Omega_i` for each agent, in agent order. The joint observation domain contains every such tuple.
- `\Omega_i^*` contains all finite ordered sequences of symbols from `\Omega_i`, including the unique length-zero sequence `\epsilon`. A local history `\bar o_i` belongs to `\Omega_i^t` when its length is `t`. Appending `o_i` puts that single symbol at the end of `\bar o_i`. Every history tuple used in policy evaluation has a common length across agents.
- `t` is a nonnegative integer history length. The action stages run from zero through one less than `T`. The transition at stage `t` produces histories of length one greater than `t`.

## Instance data

- `D` collects the state set, the local action sets in agent order, `P`, `R`, the local observation alphabets in agent order, `O`, and `T`, in that order. For the associated decision inquiry, the rational threshold `K` is appended. The instance also designates `s_0` as the initial state.
- `P` gives the probability of reaching each destination `s'` from an origin `s` under each joint action. Its entries are exact rational numbers from zero through one, inclusive.
- `R` gives one team reward for each origin `s`, joint action, and destination `s'`, including destinations with zero transition probability. The rewards are rational and may be negative, zero, or positive.
- `O` gives the probability of each complete observation tuple for each origin `s`, joint action, and destination `s'`. Its entries are exact rational numbers from zero through one, inclusive. The table allows dependence among agents’ observation components. A full row is supplied even for a transition with zero probability under `P`.
- `T` is the positive integer number of action stages and rewarded transitions. It must be strictly smaller than the number of states in `S`.
- `K` is a rational reward threshold of unrestricted sign. It is required only for the associated decision inquiry.

If any `A_i` is empty, a local policy cannot supply the action required at `\epsilon`, so there is no admissible joint policy. If the joint action domain is nonempty, the joint observation domain must be nonempty to satisfy observation normalization.

## Decision variables

The local decision `\delta_i` is a deterministic function on `\Omega_i^*`. It assigns exactly one action from `A_i` to each local history `\bar o_i`. The same history uses the same action in every state and at every combination of the other agents’ histories. The joint decision `\delta` is the collection of these local policies in agent order and has no additional choices of its own.

The exact finite policy table has one categorical entry per agent and local history of length zero through one less than `T`, including histories with zero probability under the chosen policy. If represented by action ordinals, each entry is an integer from one through the number of actions in `A_i`. Only these entries can affect the finite-horizon value. When each `A_i` is nonempty, every such table extends to a full local policy for each agent by assigning any action from `A_i` at each longer history.

## Objective

Choose an admissible `\delta` to maximize `V_\delta^T` evaluated at `s_0`. This is the expected total team reward from the first through the `T`th transition under the chosen local policies `\delta_i`. Each stage has weight one. The value is constructed from `\overline P_\delta`, `P`, and `R` as described below.

## Constraints and value definitions

### Transition probability normalization

For every origin `s` in `S` and every joint action formed by choosing `a_i` from `A_i` for each agent, the entries of `P` over all destinations `s'` in `S` must add to exactly one. This gives a complete probability distribution for the next state at each admissible origin and joint action.

### Joint observation probability normalization

For every origin `s` and destination `s'` in `S` and every joint action formed from the `A_i` sets, the entries of `O` over all complete observation tuples must add to exactly one. The sum ranges over every choice of `o_i` from `\Omega_i` for each agent. This supplies a joint observation distribution for every indexed row, including rows whose corresponding entry in `P` is zero. The latter rows are part of the input and contribute zero probability mass in the recursion.

### History probability at the starting state

For a fixed `\delta`, `\overline P_\delta` is the joint probability of being at a specified state and having the specified equal-length local histories when starting from `s`. For each possible starting state `s` in `S`, the entry with destination `s` and history `\epsilon` for every agent is exactly one. Before any transition, the system is at its starting state and all local histories are empty.

### History probability at other states at initialization

For each starting state `s` in `S` and each distinct destination `s'` in `S`, the entry of `\overline P_\delta` with all histories equal to `\epsilon` is exactly zero. The unit mass at the starting state accounts for all probability before the first transition.

### History and state probability recursion

Fix `\delta`, a starting state `s` and a destination `s'` in `S`, a history `\bar o_i` from `\Omega_i^t` for each agent at a common nonnegative length `t`, and an appended observation `o_i` from `\Omega_i` for each agent. To obtain `\overline P_\delta` for the extended histories and destination `s'`, take one contribution from each predecessor state `q` in `S` and add them all. For each `q`, multiply three quantities: the joint mass under `\overline P_\delta` for the unextended histories and state `q` starting from `s`, the probability under `P` of going from `q` to `s'` with the actions chosen by the respective `\delta_i` at those unextended histories, and the probability under `O` of the complete appended observation tuple for that same origin, joint action, and destination.

The recursion applies to all eligible histories and states, including those with zero mass. For a fixed policy and rational inputs, each mass is rational and lies between zero and one, inclusive. Applying the rule through stage `T` minus one obtains the histories generated by the final transition as well.

### Finite-horizon value definition

For every starting state `s` in `S` and fixed `\delta`, construct `V_\delta^T` by adding a contribution for every tuple of histories `\bar o_i` of common length zero through one less than `T`, every current state `q` in `S`, and every destination `s'` in `S`. For each contribution, take the joint mass under `\overline P_\delta` for those histories and state `q` starting from `s`. Multiply it by the probability under `P` of moving from `q` to `s'` under the actions prescribed by the `\delta_i` at those histories, and by the reward under `R` for that same origin, joint action, and destination. This weights each transition reward by the probability of the history and transition that yield it.

The immediate reward is already accounted for after aggregating over all observations generated by that transition. Those observations affect later action choices through `\overline P_\delta` when another action stage remains. The contribution for the last action includes the reward on the `T`th transition.

## Associated decision inquiry and jointly observable special case

The associated decision inquiry asks whether any admissible `\delta` gives a value `V_\delta^T` at `s_0` that is at least `K`. The threshold applies solely to this inquiry.

The general DEC-POMDP allows any `O` in the stated domain. The two-agent DEC-MDP special case applies when there exists a mapping `J` from pairs drawn from `\Omega_1` and `\Omega_2` to states in `S`. For every origin `s`, every destination `s'`, and every choice of `a_1`, `a_2`, `o_1`, and `o_2` from their respective local sets, a positive entry of `O` requires `J` to assign that observation pair to `s'`. Thus all positive entries for a given pair, across all origins and actions, must identify the same destination. A pair with no positive entry can be assigned any state in `S`.
