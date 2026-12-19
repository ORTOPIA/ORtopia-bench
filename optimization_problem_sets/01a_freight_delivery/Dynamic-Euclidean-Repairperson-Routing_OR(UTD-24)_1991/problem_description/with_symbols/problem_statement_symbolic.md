# Single-vehicle dynamic traveling repairman problem

A dispatcher operates one mobile repair vehicle over an unbounded horizon. Each repair request arrives with a service location and requires on-site work. The dispatcher chooses a real-time service policy to minimize the long-run expected time from a request’s arrival to completion of its on-site service.

## Service region and demand

The service region $\mathscr{A}\subseteq\mathbb{R}^2$ is supplied as input. It is bounded and convex, with strictly positive, finite planar area $A$. Demand locations are independent and uniformly distributed on $\mathscr{A}$. For any planar measurable set $B$, the probability that a demand lies in $B$ is the planar area of $B\cap\mathscr{A}$ divided by $A$.

Demands arrive according to a Poisson process with finite rate $\lambda>0$, measured in arrivals per unit time. The index $i=1,2,\ldots$ follows arrival order. The vehicle may serve demands in a different order. At $\lambda=0$, there are no arrivals, so the arrival-indexed objective is undefined.

The on-site service durations $s_i$ are nonnegative, independent across demands, and identically distributed according to the supplied common law. That law determines the strictly positive mean $\bar{s}=\mathrm{E}[s_i]$ and the second raw moment $\overline{s^2}=\mathrm{E}[s_i^2]$, obtained by averaging the squared duration. The fraction of time spent in on-site service is $\rho\in[0,1]$. For stable systems, $\rho=\lambda\bar{s}$.

## Service policy and operating constraints

The service policy is the sole decision. At each routing decision, it chooses which outstanding demand to serve using only information available to the dispatcher at that time. The policy knows future demands through their stochastic description and can use realized demand information as it becomes available. The policy may also specify where the vehicle waits when idle.

The single vehicle travels at constant unit speed between demand locations. For every demand whose on-site service has begun, the vehicle continues that service without interruption for its duration $s_i$ and may switch to another demand only after completion.

## Objective and policy-induced times

For demand $i$, $T_i$ is the elapsed time from arrival to completion of on-site service. Under a given policy, take the expectation of $T_i$ for each arrival index under the stochastic inputs and then take the limit in arrival order. This defines the steady-state system time $T\equiv\lim_{i\to\infty}\mathrm{E}[T_i]$. The dispatcher chooses an admissible policy to minimize $T$. The optimal system time is denoted by $T^*$.

The waiting time of demand $i$ is $W_i=T_i-s_i$, and the steady-state waiting time is $W\equiv T-\bar{s}$. For each served demand $i$ with a predecessor in service order, $d_i$ is the travel time from the immediately preceding demand’s location to the location of demand $i$. Its total service requirement consists of $d_i$ and $s_i$. Travel times are generally dependent. The model assumes that the steady-state expected travel time $\bar{d}\equiv\lim_{i\to\infty}\mathrm{E}[d_i]$ exists, with the limit taken in arrival order.

This is the single-vehicle formulation in Section 2 of Bertsimas and van Ryzin (1991, p. 604).
