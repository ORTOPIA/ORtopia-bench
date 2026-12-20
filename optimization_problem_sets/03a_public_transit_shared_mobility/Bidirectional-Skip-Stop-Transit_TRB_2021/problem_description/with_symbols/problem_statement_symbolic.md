# Joint bidirectional AB-type loop-corridor design

## Service design

A transit agency designs clockwise and counterclockwise service on a closed loop of length $L$. With the time-invariant origin–destination demand, operating characteristics, and cost rates known, the agency jointly chooses the line count $m_d$ and dispatch headway $H_d$ for each direction $d\in\mathcal D=\{cw,ccw\}$ and a shared stop layout described by $s(x)$ and $T(x)$. The objective measures passenger time and agency cost per hour of operation.

Both directions use the same physical stops. Two consecutive transfer stops bound a skip-stop bay. All lines serve transfer stops, and line assignments alternate at non-transfer stops under the AB pattern. Dispatches cycle regularly through the lines of direction $d$ at intervals $H_d$, so vehicles on any one of those lines arrive at intervals $m_dH_d$. A single line provides all-stop service in its direction. The stated bidirectional all-stop special case has $m_{cw}=m_{ccw}=1$ and $T(x)=1$ everywhere.

Passengers use the stops nearest their origins and destinations and arrive at their boarding stops randomly without consulting schedules. Trips between non-transfer stops assigned to different lines require one transfer. If the stops are in the same bay, these passengers also backtrack and choose the lower-cost option of backtracking before or after the transfer. Passengers who transfer without backtracking randomly choose a transfer stop between their endpoints, distributing their flow evenly across lines.

## Data and directional demand

Coordinates are measured clockwise in kilometres on $[0,L)$, with $x$ denoting an origin or evaluation location and $y$ a destination. The circumference $L$, walking speed $v_w$, vehicle cruise speed $v$, and passenger value of time $\mu$ are finite and strictly positive. Speeds are in kilometres per hour, and $\mu$ is in currency per passenger-hour. The baseline separation threshold $H_{\min}$, fixed time loss $\tau$ per served stop, and time penalty $C_t$ per transfer are finite and nonnegative and measured in hours. The stop loss covers boarding, alighting, deceleration, and acceleration. Both directions use the same vehicle characteristics, including finite nonnegative real passenger capacity $K$ per vehicle. The finite operating rates $\pi_k$ and $\pi_h$ are monetary costs per vehicle-kilometre and vehicle-hour, respectively. The finite rates $\pi_i$ and $\pi_s$ are amortized hourly construction and maintenance costs per kilometre of line and per physical stop, respectively. All rates use the same currency as $\mu$.

The given demand density $\lambda(x,y)$ on $[0,L)^2$ is nonnegative, integrable, time-invariant, and slowly varying in space. It is measured in trips per square kilometre per hour. Passengers take the shorter direction. The model assigns trips to $cw$ if $0<y-x\le L/2$ or $y-x\le -L/2$, and to $ccw$ if $-L/2<y-x\le 0$ or $y-x>L/2$. Half-loop ties go to $cw$ and coincident coordinates to $ccw$. These boundary assignments leave the density integrals unchanged.

Each base pair has the same density on six specified copies. Either coordinate alone may be shifted by $+L$ or $-L$, and both coordinates may be shifted together by $+L$ or together by $-L$. In each copy, use the density at the corresponding base pair, which is unique under the half-open coordinate convention. These copies cover the directional demand and baseline on-board integrals below. A bay window can reach beyond the base square and its six copies and the density beyond that domain is unspecified.

- For each $x\in[0,L)$, the origin density $P_d(x)$ integrates $\lambda(x,y)$ over destinations. The bounds are $[x,x+L/2]$ for $P_{cw}(x)$ and $[x-L/2,x]$ for $P_{ccw}(x)$.
- For each $y\in[0,L)$, the destination density $Q_d(y)$ integrates $\lambda(x,y)$ over origins. The bounds are $[y-L/2,y]$ for $Q_{cw}(y)$ and $[y,y+L/2]$ for $Q_{ccw}(y)$. The notation $Q_d(x)$ evaluates this same function at location $x$.
- For each direction, the hourly demand $\Lambda_d$ is the integral of $P_d$ over the full loop, equivalently the integral of $Q_d$ over the full loop. The two directional totals are finite and nonnegative and may differ.
- At each $x\in[0,L)$, the baseline on-board flow $C_d(x)$ is the integral of $\lambda(z,y)$ over trips passing $x$, in passengers per hour before adding the backtracking load. For $C_{cw}(x)$, integrate over destinations $y$ from $x$ to $z+L/2$, then over origins $z$ from $x-L/2$ to $x$. For $C_{ccw}(x)$, integrate over destinations $y$ from $z-L/2$ to $x$, then over origins $z$ from $x$ to $x+L/2$. This flow approximation uses continuous locations and is most appropriate when stop spacing is much smaller than average trip length.

## Decision domains and design-dependent quantities

For each $d\in\mathcal D$, $m_d\in\{1,2,3,4\}$ and $H_d$ is a strictly positive real number in hours. Line counts and headways may differ across directions. The shared functions $s(x)$ and $T(x)$ are continuous and slowly varying on $[0,L)$. At every location $x$ in this interval, $s(x)>0$ is local stop spacing in kilometres and $T(x)\ge 1$ is the real-valued approximation to the number of stops in a bay. The local bay length is approximated by $T(x)s(x)$. The functions have no prescribed pointwise upper bounds, endpoint matching conditions, or numerical slow-variation thresholds. The same domain for $T(x)$ applies to every choice of line counts.

At each base location, set the bay-window endpoints to $a_\pm(x)=x\pm T(x)s(x)/2$. For the modeled backtracking density $b_d(x)$, integrate $\lambda(z,y)$ over the triangle $a_-(x)\le z\le y\le a_+(x)$. Integrate first over $y$ from $z$ to $a_+(x)$ and then over $z$ from $a_-(x)$ to $a_+(x)$. Multiply the integral by $(m_d-1)(T(x)-1)^2/[m_dT(x)^3s(x)]$ to obtain the density approximation wherever the integral is defined. The factor is zero when $m_d=1$ or $T(x)=1$. Both directions use the same integral with their own line counts.

For each direction, the reciprocal commercial speed $v_d(x)^{-1}$ is the travel time per kilometre including stops. It equals $v^{-1}$ plus $\tau[(T(x)-1)/m_d+1]/[T(x)s(x)]$. This adds the time loss for the approximate number of stops served per bay, including one transfer stop, divided by the bay length. Each commercial speed uses its own directional line count.

## Objective

Minimize $GC=UT_a+UT_w+UT_v+UT_t+AC_K+AC_H+AC_I+AC_S$, in equivalent passenger-hours per hour of operation. All full-corridor integrals below are over $[0,L)$. Their finiteness is not guaranteed by the pointwise design bounds alone.

- **Access and egress, $UT_a$.** At each $x$, add $P_d(x)+Q_d(x)$ over both directions, multiply by $s(x)/(4v_w)$, and integrate along the corridor to account for walking at both ends of trips.
- **Waiting, $UT_w$.** For boarding and transfer stops, start with the sum over directions of $(2m_d-1)H_d\Lambda_d/2$. Subtract the corridor integral of the directional sum of $(m_d-1)H_d[P_d(x)+Q_d(x)]/[2T(x)]$, the correction for the transfer-stop pattern. Add the corridor integral of the signed backtracking adjustment $(m_{ccw}H_{ccw}-m_{cw}H_{cw})[b_{cw}(x)-b_{ccw}(x)]/2$, which uses the difference between individual-line headways.
- **In-vehicle time, $UT_v$.** Integrate the baseline contribution $[C_{cw}(x)+C_{ccw}(x)]v_{cw}(x)^{-1}$ and the additional ride time from backtracking. For that addition, multiply $b_{cw}(x)+b_{ccw}(x)$ by the extra time per backtracking trip, $T(x)s(x)[v_{cw}(x)^{-1}+v_{ccw}(x)^{-1}]/6$.
- **Transfer penalty, $UT_t$.** Start with the sum over directions of $[(m_d-1)/m_d]\Lambda_d$. At each $x$, weight $P_d(x)+Q_d(x)$ by $(m_d-1)/m_d$, sum over directions, and multiply by $(2T(x)-1)/(2T(x)^2)$. Subtract the corridor integral of this correction from the starting sum. Multiply the result by $C_t$ to obtain the hourly transfer-penalty approximation.
- **Vehicle distance cost, $AC_K$.** Multiply $L(H_{cw}^{-1}+H_{ccw}^{-1})$, the hourly vehicle distance across both directions, by $\pi_k/\mu$.
- **Vehicle time cost, $AC_H$.** Integrate the directional sum of $H_d^{-1}v_d(x)^{-1}$ to obtain hourly vehicle time, and multiply by $\pi_h/\mu$. This uses the commercial speed of each direction.
- **Line infrastructure cost, $AC_I$.** Charge the hourly rate on both directional loop lengths, giving $2\pi_i L/\mu$. This term is fixed by the input data.
- **Stop infrastructure cost, $AC_S$.** Integrate $1/s(x)$ to approximate the number of shared physical stops and multiply by $\pi_s/\mu$.

## Dispatch constraints

For every $d\in\mathcal D$, require $H_d\ge H_{\min}+I(m_d>1)\tau$. The indicator $I(A)$ is one if $A$ holds and zero otherwise. A direction with multiple lines adds one fixed stop loss to the baseline separation threshold.

For every $d\in\mathcal D$, the modeled directional load at $x$ is $C_d(x)+\tfrac12 T(x)s(x)[b_{cw}(x)+b_{ccw}(x)]$. Each direction receives half of the combined backtracking flow after scaling it by the local bay length. Require $H_d$ to be at most $K$ divided by the actual maximum of that direction's load over $0\le x<L$. Each quotient is defined for a finite, attained, strictly positive maximum.
