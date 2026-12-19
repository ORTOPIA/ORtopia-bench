# Finite-horizon undiscounted DEC-POMDP

## Setting and decisions

A team of cooperating agents controls a stochastic system in discrete time. For example, robots operating in different locations can act on their own sensor readings while their combined actions determine how the system evolves and what reward the team earns. The team planner knows the instance data and selects all local policies before execution. The formulation is the direct DEC-POMDP of Section 4 of *The Complexity of Decentralized Control of Markov Decision Processes*, with the stated extension from two agents to $m$ agents.

Let $m$ be an integer with $m\ge 2$, and let $i$ range from $1$ to $m$. The joint policy is $\delta=\langle\delta_1,\ldots,\delta_m\rangle$. Each $\delta_i:\Omega_i^*\to A_i$ is a deterministic function from agent $i$’s finite ordered observation histories to its action set. The history space $\Omega_i^*$ includes the unique empty history $\epsilon$. For every local history $\bar o_i$, including histories of zero probability, the policy assigns exactly one action. That action is shared across all current states and all histories of the other agents. The agent’s own observation history is its sole policy input, so the current state, other agents’ histories and any separate reward signal are excluded.

Only the policy entries for lengths $0,\ldots,T-1$ can affect the finite-horizon value. When every $A_i$ is nonempty, any assignments for those lengths extend to a full policy by choosing an arbitrary action from $A_i$ for each longer history. If any $A_i$ is empty, no admissible joint policy exists because its local policy must assign an action at $\epsilon$.

## Instance data

The state set $S$ is finite and has a designated initial state $s_0\in S$. The horizon $T$ is the positive integer number of action stages and rewarded transitions and satisfies $T<|S|$. For each agent $i$, the action set $A_i$ and the observation alphabet $\Omega_i$ are finite. Each joint action $(a_1,\ldots,a_m)$ takes one component $a_i\in A_i$ from each agent in agent order. Each joint observation $(o_1,\ldots,o_m)$ takes one component $o_i\in\Omega_i$ in the same order. Each domain contains all tuples of its respective kind.

- For every origin $s\in S$ and joint action, $P(s,a_1,\ldots,a_m,s')$ gives the probability of reaching $s'\in S$. Its entries belong to $\mathbb Q\cap[0,1]$ and sum to one over all destinations for each fixed origin and joint action.
- For every origin, joint action and destination, $R(s,a_1,\ldots,a_m,s')\in\mathbb Q$ gives one team reward. The reward may have either sign or be zero, and an entry is supplied even for a transition of probability zero.
- For every origin, joint action and destination, $O(s,a_1,\ldots,a_m,s',o_1,\ldots,o_m)$ is the input probability for the complete observation tuple. Its entries belong to $\mathbb Q\cap[0,1]$ and sum to one over all joint observation tuples for every fixed origin, joint action and destination. This normalization also applies to input rows whose corresponding $P$ entry is zero. Those rows carry zero probability mass in the recursion. The observation components may be dependent. A nonempty joint action domain requires a nonempty joint observation domain to satisfy the row sums.

The two-agent decision instance is $D=\langle S,A_1,A_2,P,R,\Omega_1,\Omega_2,O,T,K\rangle$. In the $m$-agent case, the local action sets and local observation alphabets appear in their respective positions in agent order. The final component $K\in\mathbb Q$ is supplied only for the associated decision inquiry. The instance designates $s_0$ as a member of $S$.

## Action and observation timing

The system starts in $s_0$ with every history equal to $\epsilon$. At stage $t=0,\ldots,T-1$, each history $\bar o_i$ has length $t$, and agent $i$ takes $a_i=\delta_i(\bar o_i)$. From the current state $q\in S$, the system draws the destination $s'\in S$ using $P$ under the joint action and the team earns the corresponding reward under $R$. Given the origin, joint action and destination, the system draws the full observation tuple from the corresponding row of $O$. Agent $i$ receives only $o_i$ and appends it to form $\bar o_i o_i$ before the next action, if one remains. The last action uses histories of length $T-1$. The $T$th transition supplies the last reward and generates the final observations. Its destination is governed solely by the transition law, and the decision process ends after that transition.

## History probabilities and objective

For a fixed $\delta$, $\overline P_\delta(s,\bar o_1,\ldots,\bar o_m,s')$ is the joint probability of being in $s'$ and having the stated histories of equal length when starting from $s$. For every $s\in S$, the initial mass $\overline P_\delta(s,\epsilon,\ldots,\epsilon,s')$ is one at $s'=s$ and zero at every other $s'\in S$.

For every $s,s'\in S$, every tuple of histories of a common nonnegative length and every choice of appended observations $o_i\in\Omega_i$, compute the mass $\overline P_\delta(s,\bar o_1o_1,\ldots,\bar o_mo_m,s')$ by summing over every predecessor state $q\in S$. Each summand is the product of three quantities. Use the mass $\overline P_\delta(s,\bar o_1,\ldots,\bar o_m,q)$, the probability under $P$ of moving from $q$ to $s'$ with the actions $\delta_i(\bar o_i)$, and the entry of $O$ for the appended observation tuple at that same origin, joint action and destination. The recursion applies also to histories of zero mass. Applying it through $t=T-1$ gives the joint masses after the final transition.

For each starting state $s\in S$, construct $V_\delta^T(s)$ by summing over all history tuples of common length $0,\ldots,T-1$, all current states $q\in S$ and all destinations $s'\in S$. For each term, multiply the joint mass $\overline P_\delta(s,\bar o_1,\ldots,\bar o_m,q)$ by the probability under $P$ of moving from $q$ to $s'$ with the actions $\delta_i(\bar o_i)$ and by the reward under $R$ for that same transition and joint action. For the immediate reward, summing over observations generated by the transition gives a factor of one by the normalization of $O$. Those observations affect later actions through the history recursion whenever another action remains.

Choose an admissible $\delta$ to maximize $V_\delta^T(s_0)$. This is the expected sum of the team rewards on the first through the $T$th transition, with weight one on each transition. The objective consists entirely of these transition rewards.

## Associated decision inquiry and jointly observable special case

The associated decision problem $\mathrm{DEC\text{-}POMDP}_m$ asks whether there exists an admissible $\delta$ with $V_\delta^T(s_0)\ge K$. The threshold applies solely to this inquiry.

The general model permits any $O$ satisfying the stated table conditions. For two agents, the jointly observable DEC-MDP special case arises when there exists $J:\Omega_1\times\Omega_2\to S$ such that, for every admissible combination of states, actions and observations, $O(s,a_1,a_2,s',o_1,o_2)\ne 0$ implies $J(o_1,o_2)=s'$. Thus all positive entries for the same observation pair must identify the same destination across all origins and joint actions, including rows whose transition probability is zero. A pair with no positive entry may be mapped to any state in $S$. The associated decision problem for the jointly observable case with $m$ agents is denoted by $\mathrm{DEC\text{-}MDP}_m$.
