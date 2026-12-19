# Fixed-route feeder bus design without schedule coordination

## Service region and design decisions

A transit agency designs fixed-route bus service between a trunk-line rail terminal and its catchment on a dense street grid. By symmetry, the model covers one quarter of the catchment, the closed rectangle $\Omega=[0,L]\times[0,W]$, with the terminal at $(0,0)$. The longitudinal length $L$ and transverse width $W$ are finite and strictly positive, measured in kilometers. Buses stop to collect or distribute passengers along the transverse $y$ direction and travel nonstop along the longitudinal $x$ direction to or from the terminal. Feeder headways are regular at each line location, and feeder and trunk timetables operate without coordination.

Passengers use the nearest stop on the closest line. They arrive randomly at feeder stops without consulting a timetable. The next bus takes everyone waiting for it at the terminal or a feeder stop, with per-bus loads limited by the design constraints. The agency knows the demand fields and operating and cost inputs when it designs the service. The arrival-process distribution and the initial and final operating states are unspecified.

For a supplied finite capacity $K$, in passengers per vehicle and common to both directions, the agency jointly chooses the line spacing $S_I(x)$, the collection headway $H_{Ip}(x)$, the distribution headway $H_{Id}(x)$, and the stop spacing $B(x,y)$. The first three are strictly positive, integrable real-valued functions on $[0,L]$, and $B$ is a strictly positive, integrable real-valued function on $\Omega$. Spacings are in kilometers and headways are in hours. The spacing values, including those at the boundaries, are governed by these function domains and the capacity constraints below. In the outer vehicle-size decision, the agency supplies a candidate $K$ before evaluating the spatial design at that capacity. The outer admissible capacity set, range, and integrality status are unspecified.

## Inputs and demand quantities

Let $r\in\{p,d\}$ denote direction. Collection $p$ runs from $(x,y)$ to the terminal, and distribution $d$ runs from the terminal to $(x,y)$. The given densities $\lambda_p(x,y)$ and $\lambda_d(x,y)$ are continuous, nonnegative and time-invariant on $\Omega$, in passengers per square kilometer per hour. Each field may vanish locally or everywhere.

For each direction and every $x\in[0,L]$, the full-line demand per unit of service-swath width is $\Lambda_{rx}(x)=\int_0^W\lambda_r(x,y)\,dy$. At each $(x,y)\in\Omega$, the corresponding onboard flow per unit of width is $\Lambda_{rxy}(x,y)=\int_y^W\lambda_r(x,z)\,dz$, where $z$ is the transverse integration coordinate. Both functions are continuous and nonnegative on their domains. In particular, $\Lambda_{rxy}(x,0)=\Lambda_{rx}(x)$ and $\Lambda_{rxy}(x,W)=0$. The directional hourly total $\Lambda_r=\int_0^L\Lambda_{rx}(x)\,dx$ integrates the density over the region. The combined hourly total is $\Lambda=\Lambda_p+\Lambda_d$.

The trunk headway $H_t$ is finite and strictly positive, and the feeder headway limits $H_{\min}$ and $H_{\max}$ are finite. All are in hours. The walking speed $v_W$ and bus cruise speed $v_I$ are finite and strictly positive, in kilometers per hour. The fixed loss $\tau_0$ is in hours per stop and covers deceleration, acceleration and door operation. The times $\tau_a$ and $\tau_b$ are the alighting and boarding times in hours per passenger. The transfer delays $t_{f-t}$ and $t_{t-f}$ are in hours per passenger and apply from feeder to trunk and from trunk to feeder, respectively. The feeder-to-trunk delay includes transfer walking time. All stop, boarding, alighting and transfer times are finite and nonnegative.

The average value of time $\theta$ is finite and strictly positive, in currency per hour. The amortized stop infrastructure rate $\pi_s$ is finite and nonnegative, in currency per stop per operating hour. The two vehicle rates may be supplied directly for the capacity being evaluated. Alternatively, given finite real coefficients $a_m,b_m,c_m,a_v,b_v$, use the Appendix D rates $\pi_m=a_m+b_mK+c_m\theta$ per vehicle-hour and $\pi_v=a_v+b_vK$ per vehicle-kilometer, both in currency. Under either specification, both rates must be finite and nonnegative at that capacity.

## Capacity and headway constraints

The following constraints hold at every $x\in[0,L]$, including both endpoints.

- The collection load per bus must satisfy $\Lambda_{px}(x)S_I(x)H_{Ip}(x)\le K$.
- The distribution load per bus must satisfy $\Lambda_{dx}(x)S_I(x)H_{Id}(x)\le K$.
- The collection headway must satisfy $H_{\min}\le H_{Ip}(x)\le H_{\max}$.
- The distribution headway must satisfy $\max\{H_{\min},H_t\}\le H_{Id}(x)\le H_{\max}$. Distribution buses therefore run at intervals at least as long as the trunk headway.

At zero directional line demand, the corresponding capacity inequality reduces to $0\le K$. If either density is positive anywhere in $\Omega$, feasibility requires $K>0$. Both headway bounds still apply where demand vanishes. The bounds are inclusive subject to the strictly positive headway domains, and feasibility requires $\max\{H_{\min},H_t\}\le H_{\max}$.

## One-hour generalized cost

At the supplied $K$, minimize $GC=C_S+C_{vk}+C_{vh}+C_A+C_W+C_T$ over the four spatial functions. Costs are in equivalent hours for one hour of operation. Fares are excluded as transfers between passengers and the agency. Here $C_S=C_s$ is the stop infrastructure cost. In the formulas below, functions of one coordinate are evaluated at $x$, and functions of two coordinates at $(x,y)$. Area integration $\int_\Omega f\,dA$ means $\int_0^L\int_0^W f\,dy\,dx$. Positive, integrable design functions can still yield divergent reciprocal integrals, so objective evaluation distinguishes finite costs, divergent integrals and undefined expressions.

### Passenger costs

The access and egress cost $C_A$ integrates $\frac{S_I+B}{4v_W}(\lambda_p+\lambda_d)$ over $\Omega$. One quarter of the sum of line and stop spacing is the mean walking distance, which is converted to time and weighted by demand in both directions.

The waiting and transfer cost is $C_W=C_{Wp}+C_{Wd}$.

- For $C_{Wp}$, integrate $\bigl[H_{Ip}/2+\tau_a S_IH_{Ip}\Lambda_{px}/2+t_{f-t}+H_t/2\bigr]\lambda_p$ over $\Omega$. The four times are feeder-stop waiting, terminal alighting delay based on the collection load per bus, transfer delay, and trunk waiting.
- For $C_{Wd}$, integrate $\bigl[t_{t-f}+H_{Id}/2+\tau_b S_IH_t\Lambda_{dx}/2\bigr]\lambda_d$ over $\Omega$. Feeder waiting uses half the distribution headway. Terminal boarding delay uses the swath's distribution demand accumulated over one trunk headway.

The in-vehicle cost is $C_T=C_{T1}+C_{T2}+C_{T3}$.

- For cruising, $C_{T1}$ integrates $\frac{x+y}{v_I}(\lambda_p+\lambda_d)$ over $\Omega$. Each passenger travels a cruising distance of $x+y$.
- For fixed stop losses, $C_{T2}$ multiplies the area integral of $(\Lambda_{pxy}+\Lambda_{dxy})/B$ by $\tau_0$. The reciprocal of stop spacing accounts for the number of stops per unit distance along the line.
- For delays to passengers already on board, $C_{T3}$ integrates $\tau_b S_IH_{Ip}\lambda_p\Lambda_{pxy}+\tau_a S_IH_{Id}\lambda_d\Lambda_{dxy}$ over $\Omega$. The collection contribution accounts for boarding and the distribution contribution for alighting.

### Agency costs and required fleet

- To compute $C_s$, integrate the local stop density $1/(S_I B)$ over $\Omega$ and multiply by $\pi_s/\theta$.
- To compute $C_{vk}$, integrate $\frac{W+x}{S_I}(H_{Ip}^{-1}+H_{Id}^{-1})$ over $x\in[0,L]$ and multiply by $\pi_v/\theta$. The distance $W+x$ is the full stopping segment plus the nonstop leg in one direction. The headway reciprocals are the two service frequencies.
- The vehicle-time cost is $C_{vh}=\pi_m V_h/\theta$. The continuous fleet requirement is $V_h=V_{h1}+V_{h2}+V_{h3}$. Its cruising component $V_{h1}$ integrates $\frac{W+x}{S_Iv_I}(H_{Ip}^{-1}+H_{Id}^{-1})$ over $x\in[0,L]$. Its fixed stop component $V_{h2}$ integrates $\frac{\tau_0}{S_I B}(H_{Ip}^{-1}+H_{Id}^{-1})$ over $\Omega$. Its passenger service component is $V_{h3}=(\tau_a+\tau_b)\Lambda$, which accounts for boarding and alighting in both directions.
