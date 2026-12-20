# Single-Vehicle Request Acceptance, Routing and Waiting

One vehicle serves customers in a region $\mathcal C$ over a working day of duration $T$. The depot is $o$, travel times $d(\cdot,\cdot)$ are known and each wait lasts $\bar t$. The set of customers who requested service in advance is $\mathcal C_{\rm early}\subseteq\mathcal C$. All must be served. A route exists that starts at the depot, serves all these customers and returns to the depot within the working day. Further requests arrive during the day according to a given joint distribution of arrival times and locations.

Decision epochs are indexed by $k=0,\ldots,K$, where the terminal epoch $K$ may be random. The state $s_k=(c_k,t_k,\bar{\mathcal C}_k,\tilde{\mathcal C}_k)$ records the current location, the current time, the assigned customers still awaiting service and the newly observed requests, respectively, with $c_k\in\mathcal C$ and $0\le t_k\le T$. The initial and terminal states satisfy

$$s_0=(o,0,\mathcal C_{\rm early},\varnothing),\qquad s_K=(o,t_K,\varnothing,\varnothing).$$

The operator chooses a policy $\pi$ from the set $\Pi$ of all deterministic Markov policies. At each epoch the policy selects a feasible action $x=X_k^\pi(s_k)=(a,c)$ from the current state. Each component of $a\in\{0,1\}^{|\tilde{\mathcal C}_k|}$ corresponds to a new request, with one for acceptance and zero for rejection. Decisions are irrevocable and acceptance commits the vehicle to serving the customer. Denote the newly accepted set by $\tilde{\mathcal C}'_k$. The post-decision state is

$$s_k^x=(c_k,t_k,\bar{\mathcal C}_k^x),\qquad \bar{\mathcal C}_k^x=\bar{\mathcal C}_k\cup\tilde{\mathcal C}'_k.$$

The destination $c$ must satisfy

$$c\in\bar{\mathcal C}_k\cup\tilde{\mathcal C}'_k\cup\{c_k,o\},\qquad \bar{\mathcal C}_k\cup\tilde{\mathcal C}'_k\setminus\{c_k\}\ne\varnothing\ \Longrightarrow\ c\ne o.$$

Choosing $c=c_k$ means waiting at the current location. A route must exist from $c_k$ through all assigned customers and back to the depot with travel time at most $T-t_k-\bar t\,\mathbf1_{\{c=c_k\}}$.

For $k<K$, if $c\ne c_k$, the next decision occurs on arrival at the destination. Service is credited at the departure location, giving

$$c_{k+1}=c,\qquad t_{k+1}=t_k+d(c_k,c),\qquad \bar{\mathcal C}_{k+1}=\bar{\mathcal C}_k^x\setminus\{c_k\}.$$

If $c=c_k$, the next decision occurs at the same location after the wait. The pending sets immediately before and after the current decision must be identical, so

$$c_{k+1}=c_k,\qquad t_{k+1}=t_k+\bar t,\qquad \bar{\mathcal C}_k=\bar{\mathcal C}_k^x.$$

For $0<k<K$, $\tilde{\mathcal C}_k$ consists of the requests received during $(t_{k-1},t_k]$. The reward $R(s_k,x)=|\tilde{\mathcal C}'_k|$ counts newly accepted requests that arrived during the day. Given the initial state, the operator's objective is

$$\max_{\pi\in\Pi}\ \mathbb E\!\left[\left.\sum_{k=0}^K R\bigl(s_k,X_k^\pi(s_k)\bigr)\right|s_0\right].$$
