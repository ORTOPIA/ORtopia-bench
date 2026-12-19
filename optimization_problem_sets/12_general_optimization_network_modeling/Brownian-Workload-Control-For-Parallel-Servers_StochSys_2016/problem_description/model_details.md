# Reduced equivalent workload control for a parallel-server system

## Scenario and modeling scope

An initially empty system has an infinite-capacity buffer for each job class. Jobs arrive from outside, receive one service, and leave. Heterogeneous servers operate in parallel. A server may handle several classes, and a class may be eligible for service at several servers. A scheduling decision therefore affects both the jobs accumulating in a buffer and the capacity available to other classes. The manager seeks to minimize expected discounted holding cost.

The Brownian control problem approximates this scheduling system in heavy traffic. Within the Brownian problem, the reduction to the fixed decoupled control matrix `\widetilde G` is exact under the hypotheses below. There is one workload coordinate per tree of basic service activities. The decision is a stochastic process over an infinite, continuous time horizon.

## Sets and indices

- `\mathcal I`, `\mathcal K`, and `\mathcal J` index buffers, servers, and labeled service activities. Each set consists of consecutive integers starting at one. Their respective counts `\mathbb I`, `\mathbb K`, and `\mathbb J` are positive and finite. Every buffer and server occurs in at least one activity. The activity count is at least as large as each of the two endpoint counts and at most their product. Activity `j` serves buffer `i(j)` at server `k(j)`.
- `\mathcal B` contains the activities whose coordinate `x_j^*` in the unique nominal allocation is positive. `\mathcal N` contains those whose coordinate is zero. The `\mathbb B` basic activities come first in the activity order, followed by the `\mathbb N` non-basic activities. The full control count `\mathbb P` is the server count plus the non-basic activity count.
- `\mathcal G` is the undirected graph with separate buffer and server vertices and one labeled edge per basic activity. It is a forest. Its trees `\mathcal T_\ell` are indexed by `\ell` in `\mathcal L`, numbered from one through `\mathbb L`. This tree count is the buffer count plus the server count less the basic activity count. It is also the workload dimension. The buffer, server, and basic edge sets of a tree are `\mathcal I_\ell`, `\mathcal K_\ell`, and `\mathcal B_\ell`. Their sizes are `\mathbb I_\ell`, `\mathbb K_\ell`, and `\mathbb B_\ell`. In each tree the edge count is one less than the total vertex count.
- For tree indices `\ell` and `m`, `\mathcal N^{\ell,c}` collects non-basic activities whose buffer is in the first tree, and `\mathcal N^{m,p}` collects those whose server is in the second. Their intersection `\mathcal N^\ell_m` fixes both endpoints' trees. Its size is `\mathbb N^\ell_m`. Summing these sizes over processing trees gives `\mathbb N^{\ell,c}` for a consuming tree. Summing over consuming trees gives `\mathbb N^{m,p}` for a processing tree. Order buffers and servers by increasing tree index, basic activities by increasing buffer index when their buffers differ, and non-basic activities first by consuming tree and then by processing tree.
- `\mathbf R_+` is the nonnegative real half-line, including zero, and is the time domain. For a positive integer `m`, `D^m` is the space of real vector paths of dimension `m` on that half-line that are right continuous and have finite left limits at every positive time. It carries the Skorokhod `J_1` Borel structure. `D^m_+` is the subset whose initial vector is componentwise nonnegative. The workload domain `\mathcal W` is the entire closed nonnegative orthant in workload space. Vector order is componentwise throughout.

## Parameters and their construction

### Network rates and nominal allocation

The class incidence matrix `C` has one row per buffer and the server incidence matrix `A` has one row per server. Both have one column per activity. In column `j`, put one in row `i(j)` of `C` and one in row `k(j)` of `A`. All other entries in those columns are zero. The incidence matrices are common to the heavy-traffic sequence.

The system index `r` tends to infinity along a sequence of real numbers at least one. The strictly positive class arrival rates `\lambda^r` and activity service rates `\mu^r` converge coordinatewise to strictly positive vectors `\lambda` and `\mu`. For every positive integer `n`, `\check u_i(n)` and `\check v_j(n)` are standardized interarrival and potential service times. Each sequence consists of strictly positive, independent, identically distributed draws with mean one and finite second moment. All class and activity sequences are mutually independent, and the same standardized sequences serve every system. Divide each standardized time by its corresponding system rate to obtain `u_i^r(n)` or `v_j^r(n)`. The limiting mean times are the reciprocals of `\lambda_i` and `\mu_j`. The respective squared coefficients of variation `a_i^2` and `b_j^2` are variances divided by squared means. For the standardized times these are their second moments less one. Either can be zero.

Form the class service-rate matrix `R` by multiplying each column of `C` by its activity's limiting service rate. Use the rates of system `r` in the same construction for `R^r`. The vector `\mathbf 1` has one unit entry per server. To define the nominal data, minimize the real load `\rho` over that load and a nonnegative activity allocation `x`. For each buffer, the service rate delivered by `R` at that allocation must equal its arrival rate in `\lambda`. For each server, the total allocation of its activities, read from `A`, must be at most `\rho` times its unit capacity. The optimal pair `\rho^*` and `x^*` must be unique. Its load is one and every server uses its full unit capacity. The nominal cumulative fluid allocation `\overline T^*` accrues at the constant activity rates in `x^*`.

### Brownian statistics

For each class, subtract the service rate delivered by `R^r` at `x^*` from the arrival rate of that system. Multiply this imbalance by `r` and take its limit along the sequence. The resulting vector `\theta` is the class drift and may have entries of either sign. The class driving motion `\widetilde X` starts at the origin. Its covariance rate `\Sigma` is diagonal. For class `i`, the diagonal entry `\Sigma_{ii}` starts with the arrival rate `\lambda_i` weighted by `a_i^2`. Add, for every activity serving that class, its service rate `\mu_j` weighted by both `b_j^2` and `x_j^*`. Thus a class variance rate is positive exactly when its arrivals have positive variability or at least one basic activity serving it has positive service variability.

One representative finite encoding stores a limit and a real offset for each rate. Start `r` one above the largest ratio of an absolute offset to its corresponding limit, then advance in unit steps. Obtain each system rate by adding its offset divided by `r` to its limit. Any prescribed class drift can be represented by using it for the arrival offsets and setting the service offsets to zero. A representative standardized time with a given second moment uses the variance obtained by subtracting one from that moment. Its upper value is one plus twice the variance, with probability equal to the reciprocal of one plus four times the variance. Assign the remaining probability to one half. These encodings generate data for the model. The rate limits, drift limit, independence, positivity, and moment conditions above specify the general primitives.

### Reversible displacements and local programs

Split `R` into its basic columns `H` and non-basic columns `J`. The corresponding blocks of `A` are `B` and `N`. To construct `K`, keep `A` as its upper rows and append one row per non-basic activity. Each appended row has minus one in that activity's column and zero elsewhere, giving the negative of the identity `I` on the non-basic columns. The range of `K` is the entire full-control space. For the reversible displacement set `\mathcal R`, let `x` range over real activity displacements of either sign that `K` maps to zero, and take all their images under `R`. The orthogonal complement `\mathcal R^\perp` in class space has dimension `\mathbb L` and is the row space of the workload matrix.

For each tree `\ell`, form `H^\ell` from `R` using that tree's buffer rows and basic columns, and `B^\ell` from `A` using its server rows and basic columns. For `\mathcal N^\ell_m`, take its columns from `R` on the consuming tree's buffer rows to form `J^\ell_m`, and from `A` on the processing tree's server rows to form `N^\ell_m`. Placing the rate blocks for one consuming tree side by side in processing-tree order gives `J^\ell`. All rows outside a column's indicated endpoint tree are zero in the respective incidence or rate matrix.

The augmented local tree `\widetilde{\mathcal T}_\ell` adds all internal non-basic activities `\mathcal N^\ell_\ell` to `\mathcal T_\ell`. Its local matrices `R_\ell` and `A_\ell` use the respective basic block followed by the internal non-basic block. Restrict `\lambda` to its buffers for `\lambda_\ell`, and `\mathbf 1` to its servers for `\mathbf 1_\ell`. The local primal minimizes `\rho` over the load and a nonnegative local allocation `x_\ell`. Each local buffer must receive precisely its arrival rate through `R_\ell`, and each local server's allocation through `A_\ell` must be at most the load. Its unique optimal allocation `x_\ell^*` is the restriction of `x^*` to this activity list, including zeros on internal non-basic activities. The optimal load is one. The basic columns alone provide each local arrival rate and saturate each local server. Construct `K_\ell` by appending to `A_\ell` the negative internal-activity selectors, using the local identity `I^\ell`. The local reversible space `\mathcal R_\ell` consists of the images under `R_\ell` of all real local displacements that `K_\ell` maps to zero.

The local dual maximizes the total of the buffer weights `\widetilde y^\ell` weighted by `\lambda_\ell`. The candidate buffer weights are free in sign. The server weights `\widetilde z^\ell` are nonnegative and sum to one. For every local activity, its service rate weighted by its buffer weight must be at most its server weight. The unique optimal rows `y^\ell` and `z^\ell` are strictly positive, and the optimal objective is one. The activity comparison is an equality for each basic column and is strict for each internal non-basic column. The row `y^\ell` is orthogonal to `\mathcal R_\ell`. These global and local programs define coefficients of the stochastic control problem.

### Workload matrix, full control directions, and holding rates

Extend each local row by zeros on all other trees to obtain the system rows `\widehat y^\ell` and `\widehat z^\ell`. The extended buffer rows form a basis for `\mathcal R^\perp`. Fix the vector `c` with a strictly positive scale `c_\ell` for each tree. After local dual normalization, multiply both extended rows of each tree by its scale. Stack the scaled buffer rows to form `M`, also denoted `M^c`, and the scaled server rows to form `\Pi^c`. Each row is positive precisely on its own tree's buffers or servers. Applying `M` to all nonnegative class vectors gives `\mathcal W`.

The full control matrix `G`, also denoted `G^c`, has one row per workload coordinate. Its first `\mathbb K` columns are the server idleness directions `\Upsilon^0` taken from `\Pi^c`. An idle column has just the positive scaled weight of its server in that server's tree row. The remaining columns are grouped in `\Upsilon^\ell` by consuming tree and then by processing tree. The full position `d` of a non-basic activity `j` is its global activity index less the basic count plus the server count. In that column add the scaled server weight at `k(j)` to the processing row, and subtract `\mu_j` times the scaled buffer weight at `i(j)` from the consuming row, starting from zero. For an internal activity both contributions go to the same row and leave a strictly positive entry. For an external activity the processing entry is positive and the consumption entry negative. Applying `R` and then `M` gives the same displacement as applying `K` and then `G`. Since `K` is onto, this identity determines `G` for the fixed `M`.

The class holding vector `h` has a strictly positive finite rate `h_i` for each buffer. For a nonnegative class vector `q`, the holding rate `f` totals its coordinates weighted by `h`. For a workload `w` in `\mathcal W`, its holding rate `g` is the smallest such cost over all nonnegative class vectors that `M` maps to `w`. To obtain `\kappa_\ell`, divide each `h_i` in `\mathcal I_\ell` by its positive workload coefficient `M_{\ell i}` and take the smallest ratio. This gives one positive rate per tree in `\kappa`. Fix any minimizing buffer `i_\ell^*` in each tree, including when there is a tie. The continuous selection `\phi`, also denoted `q^*`, assigns to this buffer the tree workload `w_\ell` divided by the selected buffer's workload coefficient. It assigns zero to all other buffers in the tree. This class vector reproduces `w` under `M` and attains `g`. Thus `g` is continuous and totals tree workloads weighted by `\kappa`. In every tree fix a server `k_\ell^*` connected to its selected buffer by a basic activity.

### External activities and the fixed reduced matrix

The external set `\mathcal N^{\mathrm{ext}}` consists of non-basic activities whose two endpoints lie in different trees. Its count is `\mathbb N^{\mathrm{ext}}`. Add exactly these edges to `\mathcal G` to form the undirected graph `\mathcal H`. For an external activity `j`, `t_c(j)` denotes its buffer's tree and `t_p(j)` its server's tree. The sets `a_c(\ell)` and `a_p(\ell)` collect external activities consumed and processed, respectively, in tree `\ell`. Require `\mathcal H` to be connected. For every tree the total count `\mathbb N^{\ell,p}` processed there must be at most one more than its internal non-basic count `\mathbb N^\ell_\ell`. Hence each tree processes at most one external activity, while its external consumption set can be empty or have several members. When the processing set has one member, `a_p(\ell)` also denotes that activity.

The fixed reduced matrix is denoted by both `\widehat G` and `\widetilde G`. Its reduced control count `\mathbb D` equals `\mathbb L`, with one retained column per tree. Connectedness and the processing bound give two cases.

- **Case I.** The external count equals the tree count. The graph contains a cycle and every tree processes exactly one external activity. For every `\ell` in `\mathcal L`, take `\widetilde G^\ell` from the full position of the external activity `a_p(\ell)`.
- **Case II.** The external count is one less than the tree count and the graph is a tree. Number the unique tree with empty processing set last and use that order consistently for all indexed data. For each earlier tree retain its processed external activity's full column. For the last tree retain the idle column at the full position of server `k_{\mathbb L}^*`. With one tree and no external activities this idle column is the entire reduced matrix.

Each retained external column is positive in its own processing row, negative in its consuming row, and zero elsewhere. The retained idle column has only its positive diagonal entry. `\widetilde G^+` keeps precisely the positive diagonal of the reduced matrix. The remainder `\widetilde G^-` has zero diagonal, nonpositive off-diagonal entries, and at most one negative entry per column. For every retained column, its entries weighted by `\kappa` must have a strictly positive total. This is a condition on the fixed scaled data.

### Workload Brownian law and covariance scope

The workload driving motion `\widehat\xi` starts at zero. Obtain its drift by applying `M` to `\theta`. Obtain its covariance rate by multiplying `\Sigma` on the left by `M` and on the right by the transpose of `M`. The rows of `M` have disjoint supports, so distinct workloads have zero covariance rate. The variance rate of tree `\ell` totals the class variance rates in that tree, each weighted by the square of its workload coefficient. The workload covariance is strictly positive definite exactly when every tree contains at least one class with positive variance rate. On the specified Brownian domain, an increment over any duration is jointly Gaussian with mean and covariance given by the respective rates accumulated over that duration.

The Brownian convention specifies symmetric strictly positive definite covariance. The primitive moment ranges allow a zero class variance. Class covariance is strictly positive definite exactly when every class has positive variance, and a singular class covariance can still yield a strictly positive definite workload covariance. Application of the convention at a level with singular covariance is unspecified. Both computed covariance matrices retain their stated entries. Positive variance in every class gives the unambiguous domain at both levels.

## Decision variable and weak control domain

The decision is one real vector process `\widehat U` with `\mathbb L` cumulative control coordinates. Its value depends on tree `\ell`, finite time `t` in `\mathbf R_+`, and outcome `\omega` on the chosen space. Each coordinate is finite at finite times, can jump, and has no finite upper bound. The initial and monotonicity conditions make it nonnegative almost surely throughout time. The driving motion and the control determine the workload state `\widehat W`.

The choice of control includes a filtered probability space and its designated Brownian motion. The index `\upsilon` ranges over `\mathcal V`. Each index specifies a sample space `\Lambda^\upsilon`, ambient sigma-field `\mathcal E^\upsilon`, information sigma-fields `\mathcal E_t^\upsilon`, probability measure `\mathbf Q^\upsilon`, and driving motion `\widehat\xi^\upsilon` with the prescribed law. The admissible controls on that space form `\widehat{\mathcal A}^{\upsilon}`. Their union over all spaces is `\widehat{\mathcal A}(\widetilde G)`, abbreviated `\widehat{\mathcal A}` for the fixed matrix. In the conditions below, `\Lambda`, `\mathcal E`, `\mathcal E_t`, and `\mathbf Q` refer to whichever space is chosen.

## Objective

The discount rate `\gamma` is strictly positive, finite, and fixed over the horizon. At each time `t`, weight each coordinate of `\widehat W` by the corresponding entry of `\kappa` and total over `\mathcal L` to evaluate `g`. Discount this holding rate exponentially at rate `\gamma` from time zero to `t`, and integrate the discounted rate over all time from zero to infinity. Take the expectation `\mathbf E` under the measure `\mathbf Q^\upsilon` associated with the control. This defines its cost `\widehat J^{\widetilde G}`, abbreviated `\widehat J`. The cost is nonnegative and may be infinite for an admissible control.

On each space take the infimum of this cost over `\widehat{\mathcal A}^{\upsilon}` to obtain `\widehat J^{\upsilon,*}`. Then take the infimum of those values over `\mathcal V`. The resulting optimal value `\widehat J^*`, also denoted `\widehat J^{*,\widetilde G}`, minimizes expected discounted holding cost over the full weak control domain.

This criterion carries over the network cost `\widehat J^r`. In system `r`, `T^r` records cumulative service allocations and `Q^r` counts jobs by class, including those in service. The scaled counts `\widehat Q^r` use the counts at time accelerated by the square of `r`, divided by `r`. The network cost takes the expected infinite-horizon integral of `f` at these counts with the same exponential discount.

## Admissibility constraints

### Filtration

For every pair of finite nonnegative times `s` and `t` with `s` no later than `t`, the sigma-field `\mathcal E_s` is contained in `\mathcal E_t`, which is contained in `\mathcal E`. Information available to the controller therefore accumulates with time. The filtration may include information beyond the natural filtration of `\widehat\xi`, subject to the future-increment independence condition below.

### Adaptedness

At every `t` in `\mathbf R_+`, each of `\widehat U`, `\widehat W`, and `\widehat\xi` evaluated at that time must be measurable with respect to `\mathcal E_t` and the Borel sets of the real workload-coordinate space. All three processes use the same information at that time, so a control action can depend only on information then available.

### Càdlàg path domain

Under `\mathbf Q`, the paths of `\widehat U`, `\widehat W`, and `\widehat\xi` belong almost surely to `D^{\mathbb L}` over the entire time domain. Every coordinate is right continuous starting at zero and has a finite left limit at each positive time. This gives a well-defined state and action at a jump time. The driving motion also satisfies the stronger continuity condition below.

### State equation

Almost surely under `\mathbf Q`, at all times simultaneously, start each workload coordinate with the corresponding coordinate of `\widehat\xi`. Add the cumulative displacement due to `\widehat U`. For row `\ell` of `\widetilde G`, obtain this displacement by weighting every reduced control coordinate by its entry in that row and totaling over `\mathcal L`. The result must be coordinate `\ell` of `\widehat W` for every tree. This rule accounts for a single action's effects on both endpoint trees of a retained external activity.

### Workload feasibility

Almost surely under `\mathbf Q`, every coordinate of `\widehat W` must stay in `\mathbf R_+` simultaneously for all times, so the whole path stays in `\mathcal W`. At time zero the driving motion is zero, and the displacement of the initial control through `\widetilde G` must itself be a feasible workload.

### Initial control

At time zero every coordinate of `\widehat U` indexed by `\mathcal L` must be nonnegative almost surely under `\mathbf Q`. An initial action may be positive provided its resulting workload satisfies workload feasibility.

### Cumulative control monotonicity

Almost surely under `\mathbf Q`, for every `\ell` in `\mathcal L` and every ordered pair of finite nonnegative times `s` and `t`, the coordinate `\widehat U_\ell` at the earlier time is at most its value at the later time. Each coordinate records cumulative action, so an increase cannot subsequently be undone.

### Brownian starting point

At time zero every coordinate of `\widehat\xi` indexed by `\mathcal L` is zero almost surely under `\mathbf Q`. This fixes the initial exogenous workload for the initially empty system.

### Brownian path continuity

Under `\mathbf Q`, almost every path of `\widehat\xi` is continuous in every workload coordinate throughout `\mathbf R_+`. Thus the driving fluctuations have no jumps.

### Brownian drift martingales

Here `i` indexes workload coordinates from one through `\mathbb L`. At each `t`, center the coordinate `\widehat\xi_i` by subtracting the drift accumulated over the elapsed time, using coordinate `i` of `\theta` after projection by `M`. The resulting process `Z_i` must be a martingale under `\mathbf Q` for the filtration `\mathcal E_t`. Given the information at any earlier time, its conditional expected value at a later time is its earlier value. This fixes the drift relative to the controller's information.

### Brownian covariance martingales

For every pair `i` and `j` of workload coordinates, including equal indices, multiply the centered coordinates `Z_i` and `Z_j` at each time `t`. Subtract the covariance accumulated over that elapsed time using the pair's entry in the workload covariance rate obtained from `M` and `\Sigma`. The resulting process must be a martingale under `\mathbf Q` for the same filtration. This specifies both the variance rate of each coordinate and the covariance rate of every distinct pair.

### Independence of future Brownian increments

For every `t` in `\mathbf R_+`, `\mathcal E_t` must be independent under `\mathbf Q` of the sigma-field generated by the entire future increment process of `\widehat\xi`. Each increment is the change from the value at `t` to the value any nonnegative duration later. This keeps future driving increments independent of all information available when the controller acts.

## Exact reduction and characterization of the optimum

For a matrix argument `H` with `\mathbb L` rows and a positive column count `\mathbb D` at most `\mathbb P`, the column cone `\mathcal C(H)` consists of all linear combinations of its columns with nonnegative coefficients. The full and selected matrices have the same column cone. For each full column `G^d`, choose a fixed nonnegative coefficient vector `u^d` expressing that column in the reduced directions.

An admissible full control `\widetilde U` has `\mathbb P` adapted, càdlàg, nondecreasing coordinates with nonnegative initial values. Its server coordinates record idleness and its remaining coordinates record non-basic allocations. Its workload `\widetilde W` stays in `\mathcal W` and is obtained by adding the displacement through `G` to its driving workload Brownian motion `\widetilde\xi`. On that same space keep the same driving motion for `\widehat\xi`. Weight each full control coordinate by `u^d` and add these vectors over all full positions to obtain `\widehat U`. The coefficients preserve adaptedness, path regularity, initial nonnegativity, and monotonicity. The full and reduced displacements coincide at every time, so the workload path and the expected cost `\check J` of the full control are preserved. Conversely, a reduced optimum `\widehat U^*` lifts to `\widetilde U^*` by copying each coordinate into its specifically retained full position and setting all other positions to zero. The chosen server position identifies the idle coordinate in Case II even when another full column has identical entries.

The reduced value `\widehat J^{*,\widetilde G}`, the full workload value `\check J^*`, and the Brownian control value `\widetilde J^*` coincide. On the stated Brownian domain the optimal cost is finite. Under the given hypotheses each fixed space has a unique least admissible control `\widehat U^{\upsilon,*}`. Compared with any admissible control on that space, each of its coordinates is almost surely no larger throughout time. It attains both the fixed-space and overall optimal values. Leastness characterizes the optimizer. The decision domain in the optimization still includes all admissible processes on all indexed spaces.

## Finite queue scheduling

Evaluate each network's finite renewal system as a separate scheduling problem alongside its Brownian workload problem. Start empty. Allocate service time only along eligible class–server activities, within each server’s time budget. Class counts are arrivals less actual service completions and include customers being served. Minimize expected discounted linear holding cost, observing the queue on the squared time scale and dividing population by the finite scale. Use the input's indexed rates and independent two-point renewal laws. For each network the reported physical case uses the first supplied index; other nonnegative integer indices can be evaluated. Even for a controller that knows more than the current observations, a sufficiently early first arrival and slow first potential services force positive holding cost. A feasible upper policy pairs distinct servers with distinct eligible classes in activity order, works each assigned queue FIFO and idles the other servers. Sum discounted arrival credits and subtract guaranteed departure credits to bound its cost. Report the physical interval and the Brownian interval with their respective objectives and units. Neither interval establishes asymptotic optimality of the paper's threshold policy.

## The ten published instances

The primary reference evaluates the infinite-horizon Brownian workload objective (7.2). The finite renewal queue above is an additional physical formulation. The scaled positive-probability scenario tree uses sampled increments, a time grid and a finite horizon; its realized optimum belongs to that discrete model. Give the Brownian control and report its value in the units of (7.2).

For all ten published networks the minimal oblique reflection is an optimal admissible Brownian control. The one-dimensional small_01 admits a closed-form value; its interval records numerical evaluation of that expression. The other nine cases enclose the cost of the optimal control without giving a point value.
