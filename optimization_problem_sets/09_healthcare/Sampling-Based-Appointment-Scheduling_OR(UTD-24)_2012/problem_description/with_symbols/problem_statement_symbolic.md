# Sampling-based appointment scheduling

One processor handles $n$ real jobs in the fixed order $1,\ldots,n$, followed by a dummy job $n+1$. Each job becomes available at its appointment. For example, in an operating room, an early finish can leave the room idle until the next patient is available, while a late finish can make the next patient wait or cause staff overtime.

The scheduler knows the job order, cost rates, duration support maxima, and joint duration sample. At time zero, before processing starts and before any scheduled job’s duration is realized, the scheduler chooses one appointment vector $\mathbf A=(A_1,\ldots,A_{n+1})$ for all observations. The dummy’s appointment $A_{n+1}$ is the planned makespan and is chosen with the real-job appointments. In a common base time unit, $\mathbf A\in\mathbb Z^{n+1}$ and $A_1=0$. Each remaining appointment can take any integer value, and the appointment times may occur in any numerical order. Processing still follows the job indices.

## Duration data and empirical law

The number of real jobs $n$ and the number of observations $N$ are positive integers. A realized duration vector is $\mathbf p=(p_1,\ldots,p_n,0)$, where each real-job duration is a nonnegative integer in the common time unit and the dummy duration is $p_{n+1}=0$. For each real job $i$, the supplied nonnegative integer $\bar p_i$ is the maximum of the actual marginal duration support. It can exceed the largest observed duration for that job. The largest of the supplied maxima is $\bar p_{\max}=\max\{\bar p_1,\ldots,\bar p_n\}$.

The data consist of $N$ independent draws $\mathbf p^k=(p_1^k,\ldots,p_n^k)$, for $k=1,\ldots,N$, from the same unknown discrete joint law. The durations within a draw may be dependent. Each entry satisfies $p_i^k\in\mathbb Z$ and $0\le p_i^k\le\bar p_i$ for $i=1,\ldots,n$. Append the dummy zero when evaluating each observation.

Under the empirical joint law $\hat{\mathbf p}$ on real-job duration vectors, the probability of any event is the number of observed rows satisfying the event divided by $N$. Each occurrence counts, including repeated rows. Thus a vector value has probability equal to its multiplicity divided by $N$, and an unobserved value has probability zero.

## Realized timing and cost

For each observation, let $S_i$ and $C_i$ be the realized start and completion times. The first job starts at $S_1=A_1=0$ and completes at $C_1=p_1$, using $p_1=p_1^k$ in observation $k$. At every position $i=2,\ldots,n+1$, the job starts at the later of its appointment and the preceding completion for that observation, so $S_i=\max\{A_i,C_{i-1}\}$. It completes at $C_i=S_i+p_i$, with $p_i=p_i^k$ for real jobs and $p_{n+1}=0$ for the dummy. In particular, $C_{n+1}=S_{n+1}$. These rules also cover the dummy when $n=1$.

For every real job $i$, the underage rate $u_i$ in $\mathbf u=(u_1,\ldots,u_n)$ and the overage rate $o_i$ in $\mathbf o=(o_1,\ldots,o_n)$ are finite nonnegative costs per base time unit. If $C_i<A_{i+1}$, the gap is charged at $u_i$ for processor idle time. If $C_i>A_{i+1}$, the excess is charged at $o_i$ for waiting, overtime, or both. With $x^+=\max\{0,x\}$, the total realized cost is $F(\mathbf A\mid\mathbf p)=\sum_{i=1}^n[o_i(C_i-A_{i+1})^+ + u_i(A_{i+1}-C_i)^+]$. Both charges vanish when the times coincide, and a zero rate gives zero charge on its side. The final summand compares $C_n$ with $A_{n+1}$. The dummy contributes no separate charge.

## Objective

Choose $\mathbf A$ to minimize $F_{\hat{\mathbf p}}(\mathbf A)=\frac{1}{N}\sum_{k=1}^N F(\mathbf A\mid\mathbf p^k)$ over the stated appointment domain. This is the expected realized cost under the empirical law, with timing and cost evaluated for each occurrence before averaging. The notation $\hat{\mathbf A}(N)$ denotes an empirical minimizer. The estimation target is the population objective $F_{\mathbf p}(\mathbf A)=\mathbb E_{\mathbf p}[F(\mathbf A\mid\mathbf p)]$ under the unknown true joint law.

The empirical problem admits all finite nonnegative rates. The convexity and sampling analysis uses $\alpha$-monotone rates, meaning that there exist real numbers $\alpha_i$ with $0\le\alpha_i\le o_i$ for every $i=1,\ldots,n$ such that $u_i+\alpha_i$ is nonincreasing in job order.
