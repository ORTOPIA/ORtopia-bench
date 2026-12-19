# Symbolic full security-constrained AC dispatch problem

This is the explicitly selected single-component-outage version of the selected mathematical model. It retains the full joint problem (2.8), replaces the paper's mixed e/f destination-transformer row (2.5) by transformer f from cited official (57), and reconciles official S+ segment-bound notation with the same S variables used in penalties and aggregation. These are documented source-supported repairs, not literal identity with every printed equation, and do not reproduce the paper's multi-component experimental contingencies.

Every distinct contingency label is retained, even when the same equipment outage occurs under multiple labels; its weight remains in the actual |K| average. The explicit physical squared-rating rows are normative. Abstract c/varsigma group those rows and do not add another norm constraint or a squared-residual penalty. Rational equipment formulas require finite nonzero winding ratios and a finite nonzero ratio; positive winding values are a choice of this generated family, not an extra universal mathematical restriction.

## Scenario and scope

This model jointly chooses a base-case operating point and an operating point for every supplied single-component outage. It represents a balanced, single-phase AC network with constant-power loads, fixed transformer taps and phase shifts, and continuously adjustable controllable shunts. The base-case and all contingency controls and states are decisions in one complete optimization problem; no contingency is screened out or replaced by a fixed-base evaluation. Every supplied contingency is retained, and the contingency penalty is averaged over the actual contingency set.

Generation costs are represented by convex combinations of supplied cost samples. Bus-balance and branch-rating violations are permitted only through the specified nonnegative, segmented penalty slacks. Branch apparent-power ratings use the selected squared-rating construction, with one physical slack shared by the two ends of a branch. Generator response between the base case and a contingency is imposed by the specified complementarity disjunctions. There are no binary response decisions, discrete shunt-step decisions, extra contingency reference angles, or additional angle bounds.

## Sets and indices

- $\mathcal A$ is the set of areas, indexed by $a$.
- $\mathcal E$, $\mathcal F$, and $\mathcal G$ are the primitive sets of lines, two-winding transformers, and generators. Their indices are $e$, $f$, and $g$. Primitive sets include inactive equipment.
- $\mathcal I$ is the set of buses, indexed by $i$.
- $\mathcal K$ is the nonempty set of supplied single-component contingencies, indexed by $k$. Each contingency is exactly one initially active generator, line, or transformer outage. $|\mathcal K|$ is its cardinality.
- $\mathcal H$ is the set of cost sample indices, indexed by $h$; $H_g$ is the sample-index set for active generator $g$.
- $\mathcal N$ is the penalty-segment set, indexed by $n$, and consists of segments one, two, and three.
- $E$, $F$, and $G$ are the base-case active line, transformer, and generator subsets of the corresponding primitive sets. $E_k$, $F_k$, and $G_k$ are the active subsets in contingency $k$, obtained by removing its outaged component from the corresponding base-case active set.
- $E_i^o$ and $E_i^d$ contain active lines whose origin and destination are bus $i$; $F_i^o$ and $F_i^d$ are defined analogously for transformers. $G_i$ contains active generators at bus $i$. $I_a$ contains buses in area $a$.
- $E_{ik}^o$, $E_{ik}^d$, $F_{ik}^o$, $F_{ik}^d$, and $G_{ik}$ are the corresponding incidence sets restricted to the active equipment in contingency $k$.
- $A_k$ is the set of areas affected by the outaged component: the generator bus area for a generator outage, or the endpoint areas for a branch outage. $G_k^P$ contains surviving generators in those areas and is the active-power response set. Membership is not filtered by the value of $\alpha_g$.
- $i_e^o$ and $i_e^d$ are the origin and destination buses of line $e$; $i_f^o$ and $i_f^d$ are those of transformer $f$; $i_g$ is the bus of generator $g$; and $a_i$ is the area of bus $i$.

## Parameters and fixed data

All electrical power, conductance, susceptance, and voltage-magnitude quantities use the per-unit convention. Angles are in radians, costs are in USD per hour, and $\widetilde s$ is the system power base in MVA. Loads are constant-power loads. Branch-end flow quantities denote power flowing from the indicated bus into the branch.

- $\underline v_i$ and $\overline v_i$ are the normal voltage-magnitude limits at bus $i$; $\underline v_i^K$ and $\overline v_i^K$ are the contingency voltage limits.
- $p_i^L$ and $q_i^L$ are active and reactive loads. $G_i^{FS}$ and $B_i^{FS}$ are fixed-shunt conductance and susceptance.
- $\underline p_g$, $\overline p_g$, $\underline q_g$, and $\overline q_g$ are generator output limits. $\alpha_g$ is the fixed, nonnegative, dimensionless participation factor for active generator $g$; it is not normalized and is not a decision variable.
- $G_e$, $B_e$, and $B_e^{CH}$ are line electrical parameters. $\overline R_e$ is the base-case line current rating and $\overline R_e^K$ is its contingency rating.
- $G_f$, $B_f$, $G_f^M$, and $B_f^M$ are transformer electrical parameters; $\tau_f$ and $\theta_f$ are its fixed tap ratio and phase shift. $\overline s_f$ and $\overline s_f^K$ are its base-case and contingency apparent-power ratings.
- $\underline b_i^{CS}$ and $\overline b_i^{CS}$ are the lower and upper bounds on the continuous controllable shunt susceptance at bus $i$.
- $p_{gh}$ and $c_{gh}$ are, respectively, the per-unit output and cost value of sample $h$ for active generator $g$. The samples define its convex piecewise-linear generation cost.
- $\delta$ is fixed at one half. For each segment, $\mathrm{PViolMax}_n$, $\mathrm{QViolMax}_n$, and $\mathrm{SViolMax}_n$ are the physical-unit segment caps, and $\mathrm{PViolCost}_n$, $\mathrm{QViolCost}_n$, and $\mathrm{SViolCost}_n$ are the corresponding physical-unit prices. The first two segment caps are two and fifty in their respective physical units; the third is unbounded. Each price sequence is one thousand, five thousand, and one million in its respective cost units.
- $\lambda_n^P$, $\lambda_n^Q$, and $\lambda_n^S$ are the corresponding per-unit penalty prices, formed using $\widetilde s$. The overlined $\sigma$ cap parameters are the corresponding physical segment caps converted using $\widetilde s$. The second segment has width fifty, not forty-eight.
- Electrical coefficients are fixed data, not decisions. They are constructed from the supplied equipment records and the declared per-unit conversions. Transformer taps and phase shifts remain fixed. Controllable-shunt bounds are formed from the active switched-shunt records' initial consecutive nonzero block prefixes; the shunt decisions themselves remain continuous and are not restricted to block multiples.

## Decision variables

- $u_0$ and $u_k$ are control-vector views, not additional independent variables. The base controls include $p_g$, $q_g$, and $b_i^{CS}$; contingency controls include only $b_{ik}^{CS}$.
- $y_0$ and $y_k$ are state-vector views, not additional independent variables. They include voltage magnitudes, voltage angles, branch-end flows, contingency generator outputs, and $\Delta_k$. Cost auxiliaries are also decision variables; their placement within the abstract vectors is unspecified.
- $v_i$ and $\theta_i$ are base-case bus voltage magnitudes and angles. $v_{ik}$ and $\theta_{ik}$ are their contingency counterparts. Only one base-case angle is fixed as the reference; no contingency reference angle is imposed.
- $p_g$ and $q_g$ are base-case generator active and reactive outputs. $p_{gk}$ and $q_{gk}$ are their contingency counterparts. Inactive or outaged generators have zero output.
- $b_i^{CS}$ and $b_{ik}^{CS}$ are base-case and contingency controllable-shunt susceptances. $\Delta_k$ is an unrestricted real contingency response-scale decision multiplying the fixed participation factors.
- $p_e^o$, $q_e^o$, $p_e^d$, and $q_e^d$ are base-case line-end flows; $p_f^o$, $q_f^o$, $p_f^d$, and $q_f^d$ are base-case transformer-end flows. The corresponding contingency flows carry a $k$ index and are defined for surviving branches.
- $c_g$ and $t_{gh}$ are generation-cost interpolation variables. $t_{gh}$ are nonnegative convex-combination weights. $c^\sigma$ and $c_k^\sigma$ are the unweighted base and contingency penalty-cost variables.
- $\sigma_i^{P+}$, $\sigma_i^{P-}$, $\sigma_i^{Q+}$, and $\sigma_i^{Q-}$ are aggregate base-case bus-balance slacks; their $k$-indexed counterparts are contingency slacks. Positive and negative slacks are each nonnegative and are not required to be complementary.
- $\sigma_{in}^{P+}$, $\sigma_{in}^{P-}$, $\sigma_{in}^{Q+}$, and $\sigma_{in}^{Q-}$, along with their $k$-indexed counterparts, are the bus penalty-segment variables.
- $\sigma_e^S$ and $\sigma_f^S$ are the single aggregate base-case rating slacks for a line and transformer, respectively. $\sigma_{ek}^S$ and $\sigma_{fk}^S$ are the contingency aggregate rating slacks, defined for every $e$ in $E$ and every $f$ in $F$, including outaged branches. Each active branch uses one such slack at both endpoints.
- $\sigma_{en}^S$, $\sigma_{fn}^S$, $\sigma_{ekn}^S$, and $\sigma_{fkn}^S$ are the single branch rating penalty-segment families. There is no second branch slack family with a plus superscript. Each aggregate branch slack is the sum of its segment variables.
- The schematic nonnegative slack vectors $\varsigma_0$, $\varsigma_k$, $\varsigma_0^+$, $\varsigma_0^-$, $\varsigma_k^+$, and $\varsigma_k^-$ represent the physical aggregate rating slacks and aggregate bus slacks described above. They do not introduce duplicate variables.

## Objective

Minimize the sum of base-case generation cost, the base-case penalty, and the uniformly averaged contingency penalties. The generation-cost contribution is the sum of $c_g$ over active generators $g$ in $G$. The base penalty is $\delta$ times $c^\sigma$; each contingency penalty is weighted by one minus $\delta$, and their sum over $k$ in $\mathcal K$ is divided by the actual cardinality $|\mathcal K|$. The averaging is applied exactly once. The base and contingency penalty variables are unweighted internally and price the bus active-balance, bus reactive-balance, and branch-rating segment violations using $\lambda_n^P$, $\lambda_n^Q$, and $\lambda_n^S$.

## Constraint families

### Generation cost interpolation

For each active generator $g$ in $G$, $c_g$ is the sample-cost-weighted convex combination using $t_{gh}$ for $h$ in $H_g$. The same weights reproduce base output $p_g$ from the sample outputs $p_{gh}$. Every weight is nonnegative and the weights for that generator sum to one. This represents the convex piecewise-linear cost on the convex hull of its samples; it does not use extrapolation or an SOS2 restriction.

### Penalty cost definitions

The base penalty $c^\sigma$ sums over segments $n$ in $\mathcal N$: the $P$ prices times both active-balance segment slacks over buses $i$ in $\mathcal I$, the $Q$ prices times both reactive-balance segment slacks over those buses, and the $S$ prices times the line and transformer segment slacks over $e$ in $E$ and $f$ in $F$. For each $k$ in $\mathcal K$, $c_k^\sigma$ has the corresponding contingency bus slacks over all buses and contingency branch slacks over surviving lines $e$ in $E_k$ and transformers $f$ in $F_k$. Thus outaged branches do not enter that contingency's branch penalty, even though their contingency segment aggregates and caps are defined.

### Slack aggregation

For every bus $i$ in $\mathcal I$, each base aggregate active or reactive balance slack is the sum over $n$ in $\mathcal N$ of its corresponding segment variables. For every contingency $k$ and bus $i$, the same rule defines each contingency aggregate bus slack. For every line $e$ in $E$ and transformer $f$ in $F$, each base aggregate rating slack is the sum of its corresponding $S$ segments. For every $k$, the contingency aggregate line and transformer slacks are also defined by segment sums over all $e$ in $E$ and all $f$ in $F$, not just $E_k$ and $F_k$. These equalities connect the slacks used in physical balances and ratings to the priced and capped segments.

### Segment domains

For every $i$ in $\mathcal I$ and $n$ in $\mathcal N$, each base bus segment is nonnegative and no greater than its corresponding overlined bus cap. Each contingency bus segment for $i$, $k$ in $\mathcal K$, and $n$ uses the same corresponding cap. For every $e$ in $E$ and $f$ in $F$, base line and transformer $S$ segments are nonnegative and bounded above by their corresponding overlined branch caps. Their contingency counterparts are also nonnegative and use those corresponding caps for every $k$ in $\mathcal K$; this includes all-$E$ and all-$F$ segment domains, including outaged branches. Caps apply directly to the single $S$ segment family.

### Primary bounds

For each bus $i$ in $\mathcal I$, $v_i$ lies between $\underline v_i$ and $\overline v_i$. For each active generator $g$ in $G$, $p_g$ and $q_g$ lie within their respective generator limits; for each primitive generator outside $G$, both base outputs are fixed to zero. For every $k$ in $\mathcal K$, $v_{ik}$ lies between $\underline v_i^K$ and $\overline v_i^K$. A generator in $G_k$ has $p_{gk}$ and $q_{gk}$ within its respective generator limits, while every primitive generator outside $G_k$, including the outaged unit, has both contingency outputs fixed to zero. At every bus, $b_i^{CS}$ and each $b_{ik}^{CS}$ lie within the constructed controllable-shunt bounds. These bounds do not introduce commitment or post-contingency entry of initially inactive units.

### Base reference angle

At the single selected reference bus $i$ in $\mathcal I$, the base-case angle $\theta_i$ is fixed to zero to set the angular reference. The source does not select a particular bus. No corresponding constraint is imposed on $\theta_{ik}$.

### Flow definitions

The following equalities define every retained branch-end flow. The same electrical coefficients and fixed transformer parameters are used in base and contingency states; contingency equations use contingency-indexed voltages and angles and are imposed only on surviving equipment.

- For each $e$ in $E$, $p_e^o$ is the origin-end series-conductance self term, less the cross-voltage term using $G_e$, $B_e$, the cosine and sine of the origin-minus-destination angle difference, and the product of the two endpoint voltage magnitudes. $q_e^o$ is the negative origin-voltage-squared term using $B_e$ and half of $B_e^{CH}$, plus the cross-voltage term using $B_e$ times the cosine and $G_e$ times the negative sine of that same directed angle difference.
- For each $e$ in $E$, $p_e^d$ and $q_e^d$ use the destination voltage-squared self terms and the destination-minus-origin angle difference. The active-flow cross term has negative conductance and negative susceptance contributions. The reactive-flow cross term has susceptance times cosine and negative conductance times sine, with the same charging contribution as at the origin.
- For each $f$ in $F$, $p_f^o$ has a self term using $G_f$ divided by the square of $\tau_f$, together with $G_f^M$. Its cross term uses $G_f$ and $B_f$ divided by $\tau_f$ and the cosine and sine of the origin-minus-destination angle difference shifted by subtracting $\theta_f$; both cross contributions are subtracted. $q_f^o$ has the negative self term using $B_f$ divided by the square of $\tau_f$, together with $B_f^M$; its cross term uses $B_f$ times cosine and negative $G_f$ times sine, each divided by $\tau_f$, at that same shifted angle difference.
- For each $f$ in $F$, $p_f^d$ has the destination self term using $G_f$; its cross contributions, using $G_f$ and $B_f$ divided by $\tau_f$, are both negative and use the destination-minus-origin angle difference shifted by adding $\theta_f$. $q_f^d$ has the negative destination self term using $B_f$; its cross term uses $B_f$ times cosine and negative $G_f$ times sine at that same shifted angle difference, with both coefficients divided by $\tau_f$.
- For each $k$ in $\mathcal K$ and each surviving $e$ in $E_k$, the four contingency line flows use $v_{i_e^o k}$, $v_{i_e^d k}$, and the corresponding contingency angles. The origin active-flow self term uses $G_e$; its cross term has negative $G_e$ cosine and negative $B_e$ sine at the origin-minus-destination angle difference. The origin reactive-flow self term uses negative $B_e$ and half of $B_e^{CH}$; its cross term has $B_e$ cosine and negative $G_e$ sine. The destination active and reactive flows use the destination self terms and reverse the directed angle difference, with the same respective cross-term coefficient signs and charging convention.
- For each $k$ in $\mathcal K$ and each surviving $f$ in $F_k$, the four contingency transformer flows use the contingency endpoint voltages and angles. Their self terms use the same $G_f$, $B_f$, $G_f^M$, $B_f^M$, and $\tau_f$ structure as the corresponding base flows. Origin cross terms use the origin-minus-destination angle difference shifted by subtracting $\theta_f$; destination cross terms use the destination-minus-origin difference shifted by adding $\theta_f$. Their conductance, susceptance, cosine, and sine signs are the same as in the respective base origin and destination definitions.

### Bus balances

For each base-case bus $i$ in $\mathcal I$, the active balance equates active generation from $G_i$, less active load, fixed-shunt conductance consumption, and all incident line and transformer active flows at their appropriate ends, to the positive active-balance slack less the negative active-balance slack. The reactive balance equates reactive generation from $G_i$, less reactive load, plus the fixed and controllable shunt susceptance contribution multiplied by squared bus voltage, and less all incident reactive branch-end flows, to the positive reactive-balance slack less the negative reactive-balance slack.

For every $k$ in $\mathcal K$ and $i$ in $\mathcal I$, impose the corresponding contingency active and reactive balances. They use $G_{ik}$, the contingency loads and bus voltages, $b_{ik}^{CS}$, contingency branch-end flows, and the $k$-indexed aggregate bus slacks. Incident branches are restricted to $E_{ik}^o$, $E_{ik}^d$, $F_{ik}^o$, and $F_{ik}^d$. All aggregate bus slacks appearing in these balances are nonnegative. The two slack directions are not required to be mutually exclusive.

### Squared ratings and schematic mapping

Both ends use the same branch slack. The entire right-hand sum is squared; contingency rows substitute the contingency rating, voltage and slack:

$$
(p_e^a)^2+(q_e^a)^2\leq(\overline R_e v_{i_e^a}+\sigma_e^S)^2,\qquad e\in E,\ a\in\{o,d\}.
$$

$$
(p_f^a)^2+(q_f^a)^2\leq(\overline s_f+\sigma_f^S)^2,\qquad f\in F,\ a\in\{o,d\}.
$$

At each end of every active base-case line $e$ in $E$, the sum of squared active and reactive flow components is at most the square of the entire sum of $\overline R_e$ times that endpoint's voltage magnitude and the shared slack $\sigma_e^S$. At each end of every active base-case transformer $f$ in $F$, the squared flow-pair magnitude is at most $(\overline s_f+\sigma_f^S)^2$. The transformer index is $f$ at both ends. The line or transformer slack is nonnegative and shared across its two endpoint ratings.

For every $k$ in $\mathcal K$, the same two-end rule applies to each surviving line $e$ in $E_k$ using $\overline R_e^K$, the corresponding contingency endpoint voltage, and $\sigma_{ek}^S$; it applies to each surviving transformer $f$ in $F_k$ using $\overline s_f^K$ and $\sigma_{fk}^S$. The contingency physical rating constraints are imposed only on surviving branches. The all-$E$ and all-$F$ definitions of segment aggregates and caps still apply, including for an outaged branch.

The physical slack is the same aggregate branch slack defined by the segment sums. The corresponding schematic $\varsigma_0$ or $\varsigma_k$ component represents that slack; its schematic rating violation is the endpoint flow-pair Euclidean norm minus the applicable rating, with the line rating including terminal voltage. Since ratings and slacks are nonnegative, the squared rows express the same norm rating allowance. The penalty prices the $S$ segment variables, not a squared residual, and no duplicate slack is introduced. The unsquared norm rows are not additionally enforced.

### Nonparticipating active response

For each $k$ in $\mathcal K$ and surviving generator $g$ in $G_k$ but not in $G_k^P$, contingency active output $p_{gk}$ equals its base-case output $p_g$. This preserves base active output for surviving generators that do not participate in active-power response.

### Participating active response

For each $k$ in $\mathcal K$ and each participating generator $g$ in $G_k^P$, $p_{gk}$ and the response residual $p_g+\alpha_g\Delta_k-p_{gk}$ obey the specified two-branch complementarity disjunction. In its lower-bound branch, the output is on or above $\underline p_g$, the residual is nonpositive, and the two quantities are complementary. In its upper-bound branch, the output is on or below $\overline p_g$, the residual is nonnegative, and the two quantities are complementary. The ordinary generator bounds also apply. This permits interior output when the residual is zero and enforces the appropriate generator limit when response is constrained at a limit. No binaries, projected response rule, or active-set replacement is imposed.

### Reactive response

For every $k$ in $\mathcal K$ and surviving generator $g$ in $G_k$, $q_{gk}$ and the voltage-difference residual $v_{i_g}-v_{i_g k}$ obey the specified two-branch complementarity disjunction. In its lower-bound branch, the reactive output is on or above $\underline q_g$, the residual is nonpositive, and the two quantities are complementary. In its upper-bound branch, the reactive output is on or below $\overline q_g$, the residual is nonnegative, and the two quantities are complementary. The ordinary reactive generator bounds also apply. Thus an interior reactive output requires the specified voltage residual to vanish, while an output at a limit may satisfy the corresponding signed residual. No binaries, projection, or fixed active segment is added.

## Scope notes

The source's printed mixed line/transformer subscripts in the base transformer destination rating are not used as an operative rule: the rating applies to transformer $f$ at both ends. The printed branch segment-cap superscript discrepancy does not create a second branch slack family; the model uses the single $S$ family for penalties, aggregation, and caps. The contingency penalty denominator is the actual, positive $|\mathcal K|$; no zero-contingency convention is introduced.
