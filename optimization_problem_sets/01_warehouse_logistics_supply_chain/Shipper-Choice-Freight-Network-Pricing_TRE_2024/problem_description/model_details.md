# Final deterministic CD-SNDP MILP

## Scenario and formulation scope

An intermodal freight operator chooses vehicle assignments, transport-service frequencies, origin–destination prices, and cargo allocations. Services connect terminals through closed sequences of directed legs and may include intermediate stops. The operator faces limited fleet availability and transport capacity, operating costs, and competing transport alternatives. Shippers’ deterministic utilities connect service frequency and price with the allocation of demand.

The selected model contains objective 19, inherited constraints 2–7 and 9–11, final constraints 20–35, and frequency cap 56. Competing utilities are fixed and do not respond to the operator’s decisions. This is one deterministic model, without random utility samples, scenario indices, or a separate lower-level optimization problem.

The description follows the specification’s explicit variable declarations and derived indexing scopes. In particular, it interprets `\mathbb N` as the nonnegative integers. The supplied material also contains conflicting statements leaving inclusion of zero unresolved; therefore, this convention is an explicitly selected reading, not an assertion that every supplied passage agrees. The indexing qualifications are stated below.

## Sets and indices

- `G` is the directed transport network. Its terminal set is `\mathcal N`, with terminals indexed by `i` and `j`.
- `\mathcal A` contains every ordered pair of distinct terminals. It serves as both the directed-arc set and the origin–destination pair set. For an OD pair, `i` is the origin and `j` is the destination.
- `\mathcal S` is the set of candidate transport services, indexed by `s`.
- `\mathcal K` is the set of vehicle types, indexed by `k`.
- `\mathcal H` is the set of competing alternatives, indexed by `h`.
- `\mathcal L_s` is the ordered sequence of directed leg occurrences of service `s`, indexed by `l_s`. Consecutive legs connect, and the service returns to its starting terminal. Separate occurrence identifiers distinguish repeated traversals of an arc.
- `\mathcal B_{sk}` denotes the specification’s digit positions for service `s` and vehicle type `k`, indexed by `b`. Positions start at zero and end immediately before the digit count `B_{sk}`. A zero digit count gives an empty digit set. The canonical product and domain rows instead use the otherwise undefined symbol `\mathcal B`; this description follows the specification’s binding of that shorthand to the corresponding `\mathcal B_{sk}`. No common padded digit range is introduced.

## Parameters

### Fleet, time, capacity, and costs

For every vehicle type `k` in `\mathcal K`, `V_k` is the available number of vehicles, a nonnegative integer, and `Q_k` is vehicle capacity in twenty-foot equivalent units, or TEUs.

`T^{\max}` is the maximum operating time during the planning horizon. For every service `s` in `\mathcal S` and type `k` in `\mathcal K`, `t_{sk}^{\mathrm{sail}}` is sailing time per service cycle and `t_{sk}^{\mathrm{port}}` is port time per cycle. All time quantities use compatible units. Their combined cycle time must be nonzero for the cycle calculation to be defined.

`W_{sk}` is the maximum number of service cycles one vehicle can perform. Calculate it by dividing `T^{\max}` by the combined sailing and port time for the same service and type. Do not round this result.

`c_{sk}^{\mathrm{FIX}}` is the fixed operating-cost coefficient in euros charged for each unit of service-type frequency. `c_{ijsk}^{\mathrm{VAR}}` is the variable transport cost in euros per TEU for an OD movement using service `s` and type `k`. The generic formulation supplies no additional numerical range or sign restriction for these cost coefficients.

### Demand and incidence

For every OD pair in `\mathcal A`, `D_{ij}` is the aggregated demand in TEUs. Demand is nonnegative and need not be integer.

For every OD pair, service `s`, and leg occurrence `l_s` in `\mathcal L_s`, `\delta_{ijl_s}` is one when the supplied route for that OD movement uses that leg occurrence, and zero otherwise. These are explicit routing data consistent with the service topology. If either OD endpoint is absent from the service, all corresponding leg incidences are zero. Repeated terminal visits do not imply an automatic route-selection rule.

For every OD pair and service `s`, `\phi_{ijs}` is one exactly when both OD terminals occur in the service, and zero otherwise. It is determined by terminal membership in the service.

### Deterministic utility coefficients

For every OD pair, `\bar U_{ij}^{O}` is the fixed exogenous component of the operator’s utility, rather than the full utility. `\beta_c` weights price, and `\beta_f` weights frequency. For every OD pair and competitor `h` in `\mathcal H`, `U_{ij}^{h}` is that competitor’s fixed deterministic utility.

These utility inputs are finite real data. No generic sign is imposed on `\beta_c` or `\beta_f`. Because the objective divides by `\beta_c`, that coefficient must be nonzero for the objective to be defined. This is a requirement for evaluating the input data, not an added decision constraint; no zero-coefficient convention is supplied.

### Frequency digit counts

For every service and vehicle type, calculate `B_{sk}` by multiplying `W_{sk}` by `V_k`, adding one, taking the base-two logarithm, and applying the ceiling operation. The logarithm must be defined, and the resulting digit count must be a nonnegative integer. Construct `\mathcal B_{sk}` from this count. Do not round `W_{sk}` or replace this calculation with a digit count derived from the frequency cap of 35.

### Disjunction coefficients

For each OD pair, `M_{ij}^{\mathrm I}` bounds the operator’s utility slack in its disjunction, and `M_{ij}^{\mathrm{II}}` bounds total operator cargo in its disjunction. For each OD pair and competitor, `M_{ij}^{\mathrm I h}` and `M_{ij}^{\mathrm{II}h}` play the corresponding utility-slack and cargo roles.

All four families are fixed finite input coefficients. No universal numerical values or complete valid-bound construction are prescribed. Their inclusion does not establish equivalence to an unrestricted-price complementarity precursor, and no independent finite upper bound on price is added.

## Decision variables and derived quantities

- For every service `s` and type `k`, `v_{sk}` is the number of assigned vehicles, and `f_{sk}` is service frequency. Both use the integer domain `\mathbb N`, interpreted here as including zero.
- For every OD pair, `p_{ij}` is the continuous nonnegative price in euros per TEU. The same OD price applies across the operator’s services and vehicle types. It has no separate finite upper bound.
- For every OD pair, service, and type, `x_{ijsk}` is continuous nonnegative operator cargo in TEUs.
- For every OD pair and competitor, `z_{ij}^{h}` is continuous nonnegative competitor cargo in TEUs.
- For every service, type, and digit position in `\mathcal B_{sk}`, `f_{skb}` is a binary digit of the service frequency.
- For every OD pair, service, type, and corresponding digit position, `a_{ijskb}` is an integer auxiliary for the digit–cargo product. It uses `\mathbb N`, with the same zero-inclusive interpretation. Its integer domain is retained even though `x_{ijsk}` is continuous.
- For every OD pair, `\lambda_{ij}` is the continuous multiplier associated with demand conservation. Its specified nonnegative domain is retained.
- For every OD pair, `y_{ij}^{\mathrm I}` and `y_{ij}^{\mathrm{II}}` are the operator’s binary utility-slack and cargo indicators.
- For every OD pair and competitor, `y_{ij}^{\mathrm I h}` and `y_{ij}^{\mathrm{II}h}` are the corresponding binary competitor indicators.

For every OD pair, `f_{ij}` is a derived aggregate frequency. Obtain it by weighting each `f_{sk}` by `\phi_{ijs}` and adding the contributions over all services in `\mathcal S` and types in `\mathcal K`.

`U_{ij}^{O}` is the derived full deterministic operator utility. It consists of `\bar U_{ij}^{O}`, the price `p_{ij}` weighted by `\beta_c`, and the aggregate frequency `f_{ij}` weighted by `\beta_f`, added together. Neither `f_{ij}` nor `U_{ij}^{O}` is independent numerical input or an additional independent decision.

## Objective 19

Maximize the specified deterministic profit objective. For each OD pair in `\mathcal A`, assemble the following four contributions:

1. Demand `D_{ij}` multiplied by its multiplier `\lambda_{ij}`.
2. Competitor utility `U_{ij}^{h}` multiplied by competitor cargo `z_{ij}^{h}`, added over every `h` in `\mathcal H`.
3. The exogenous operator utility `\bar U_{ij}^{O}` multiplied by `x_{ijsk}`, added over every service in `\mathcal S` and type in `\mathcal K`.
4. For each service and type, weight each `a_{ijskb}` by two raised to its digit position `b`, and add these weighted auxiliaries over that pair’s digit positions. Weight the resulting amount by `\phi_{ijs}`, add over all services and types, and multiply the result by `\beta_f`.

Add these four contributions, multiply their total by the negative reciprocal of `\beta_c`, and add the resulting OD contributions over `\mathcal A`. From that total, subtract the fixed operating costs obtained by multiplying each `c_{sk}^{\mathrm{FIX}}` by `f_{sk}` and adding over services and types. Also subtract the variable costs obtained by multiplying each `c_{ijsk}^{\mathrm{VAR}}` by `x_{ijsk}` and adding over all OD pairs, services, and types.

The frequency contribution uses the cargo auxiliary belonging to the same service and vehicle type as its frequency digit. It contains no cross-service or cross-type frequency–cargo terms. The objective is retained in this form even though the full utility definition uses aggregate OD frequency. Equivalence to a separate precursor revenue formulation is not asserted.

## Constraints

### fleet_limit_2

For each type `k` in `\mathcal K`, add `v_{sk}` over all services `s` in `\mathcal S`. This total must not exceed `V_k`, so vehicle assignments stay within the fleet available for that type.

### frequency_vehicle_link_3

For each service `s` in `\mathcal S` and type `k` in `\mathcal K`, `f_{sk}` must not exceed `W_{sk}` multiplied by `v_{sk}`. Thus assigned vehicles must provide enough service cycles to support the chosen frequency.

### leg_capacity_4

For each service `s`, type `k`, and leg occurrence `l_s` in `\mathcal L_s`, weight every OD cargo `x_{ijsk}` by `\delta_{ijl_s}` and add over `\mathcal A`. This leg load must not exceed `Q_k` multiplied by `f_{sk}`. Capacity is enforced separately for each leg occurrence and vehicle type.

### service_applicability_5

For each OD pair in `\mathcal A`, service `s` in `\mathcal S`, and type `k` in `\mathcal K`, `x_{ijsk}` must not exceed the total obtained by weighting `D_{ij}` by `\delta_{ijl_s}` and adding over every leg occurrence in `\mathcal L_s`. Each used leg occurrence contributes another full demand amount to this upper bound. If no leg is used, the allocation must be zero. The incidence-weighted demand total is retained as specified.

### price_nonnegativity_6

For every OD pair in `\mathcal A`, `p_{ij}` must be nonnegative. This prevents negative operator prices without imposing a separate finite price ceiling.

### vehicle_frequency_integer_domain_7

For every service in `\mathcal S` and type in `\mathcal K`, both `v_{sk}` and `f_{sk}` belong to `\mathbb N`. Under the expressly selected domain convention, they are nonnegative integers. Vehicle assignments and service frequencies therefore cannot be fractional; the conflicting supplied statements about zero remain subject to the qualification above.

### demand_conservation_9

For every OD pair in `\mathcal A`, add `x_{ijsk}` over all services in `\mathcal S` and types in `\mathcal K`, then add `z_{ij}^{h}` over all competitors in `\mathcal H`. The combined amount must equal `D_{ij}`. All demand is allocated between the operator and competing alternatives.

### operator_cargo_nonnegativity_10

For every OD pair in `\mathcal A`, service in `\mathcal S`, and type in `\mathcal K`, `x_{ijsk}` must be nonnegative. Its declared domain is continuous; any further integrality effects arise from the retained integer auxiliaries and their constraints.

### competitor_cargo_nonnegativity_11

For every OD pair in `\mathcal A` and competitor `h` in `\mathcal H`, `z_{ij}^{h}` must be nonnegative. Competitor cargo is continuous.

### frequency_binary_expansion_20

For every service in `\mathcal S` and type in `\mathcal K`, reconstruct `f_{sk}` by weighting each `f_{skb}` by two raised to digit position `b` and adding all such contributions. Positions begin at zero and end immediately before `B_{sk}`, as encoded by `\mathcal B_{sk}`. The reconstructed amount must equal the service frequency. An empty digit range reconstructs zero.

### product_upper_digit_21

For every OD pair, service, type, and digit position in the corresponding `\mathcal B_{sk}`, `a_{ijskb}` must not exceed `D_{ij}` multiplied by `f_{skb}`. A zero digit therefore forces the nonnegative auxiliary to zero; an active digit permits an auxiliary no larger than demand.

### product_upper_cargo_22

For every OD pair, service, type, and corresponding digit position, `a_{ijskb}` must not exceed `x_{ijsk}`. The auxiliary cannot exceed its own service-type cargo allocation.

### product_lower_23

For every OD pair, service, type, and corresponding digit position, the lower bound on `a_{ijskb}` depends on `f_{skb}`. When the digit is one, the auxiliary must be at least `x_{ijsk}`. When the digit is zero, it must be at least the amount obtained by subtracting `D_{ij}` from `x_{ijsk}`. Together with the two upper bounds and the auxiliary domain, these rules implement the digit–cargo product without an additional nonlinear equality.

### operator_utility_dual_bound_24

For every OD pair in `\mathcal A`, `\lambda_{ij}` must not exceed the negative of the full operator utility `U_{ij}^{O}`. That utility includes `\bar U_{ij}^{O}`, the contribution of `p_{ij}` weighted by `\beta_c`, and the contribution weighted by `\beta_f` from all `f_{sk}` selected by `\phi_{ijs}` over `\mathcal S` and `\mathcal K`. This establishes a nonnegative gap between negative operator utility and the multiplier.

### operator_utility_slack_disjunction_25

For each OD pair in `\mathcal A`, negate the same full operator utility used in the preceding bound and then subtract `\lambda_{ij}`. This utility slack must not exceed `M_{ij}^{\mathrm I}` multiplied by `y_{ij}^{\mathrm I}`. The utility uses `\bar U_{ij}^{O}`, `\beta_c`, `p_{ij}`, `\beta_f`, `\phi_{ijs}`, and `f_{sk}`, with frequency contributions added over `\mathcal S` and `\mathcal K`. A zero indicator forces the nonnegative slack to zero; an indicator of one subjects it to the supplied coefficient.

### operator_cargo_disjunction_26

For every OD pair in `\mathcal A`, total operator cargo, obtained by adding `x_{ijsk}` over `\mathcal S` and `\mathcal K`, must not exceed `M_{ij}^{\mathrm{II}}` multiplied by `y_{ij}^{\mathrm{II}}`. A zero indicator prevents operator cargo for that OD pair. An indicator of one leaves the stated big-M cargo bound in force.

### operator_complementarity_exclusivity_27

For every OD pair in `\mathcal A`, at most one of `y_{ij}^{\mathrm I}` and `y_{ij}^{\mathrm{II}}` may be one. Both may be zero. Together with the utility-slack and cargo bounds, this prevents positive operator cargo and positive operator utility slack from occurring simultaneously.

### competitor_utility_dual_bound_28

For every OD pair in `\mathcal A` and competitor `h` in `\mathcal H`, `\lambda_{ij}` must not exceed the negative of `U_{ij}^{h}`. This establishes a nonnegative competitor utility slack for each alternative.

### competitor_utility_slack_disjunction_29

For every OD pair in `\mathcal A` and competitor in `\mathcal H`, negate `U_{ij}^{h}` and subtract `\lambda_{ij}`. The resulting slack must not exceed `M_{ij}^{\mathrm I h}` multiplied by `y_{ij}^{\mathrm I h}`. A zero indicator forces that competitor’s nonnegative utility slack to zero; an indicator of one leaves the supplied big-M bound in force.

### competitor_cargo_disjunction_30

For every OD pair in `\mathcal A` and competitor in `\mathcal H`, `z_{ij}^{h}` must not exceed `M_{ij}^{\mathrm{II}h}` multiplied by `y_{ij}^{\mathrm{II}h}`. A zero indicator prevents cargo allocation to that competitor for the OD pair; an indicator of one permits cargo subject to the stated bound and the other constraints.

### competitor_complementarity_exclusivity_31

For every OD pair in `\mathcal A` and competitor in `\mathcal H`, at most one of `y_{ij}^{\mathrm I h}` and `y_{ij}^{\mathrm{II}h}` may be one. Both may be zero. This prevents a competitor from simultaneously having positive cargo and positive utility slack.

### frequency_digit_binary_domain_32

For every service in `\mathcal S`, type in `\mathcal K`, and position in its `\mathcal B_{sk}`, `f_{skb}` must be either zero or one. These binary values supply the frequency expansion. The canonical shorthand `\mathcal B` is bound to that service-type digit range as explained above.

### product_auxiliary_integer_domain_33

For every OD pair in `\mathcal A`, service in `\mathcal S`, type in `\mathcal K`, and position in its `\mathcal B_{sk}`, `a_{ijskb}` belongs to `\mathbb N`, interpreted here as the nonnegative integers. This restriction is retained. When a frequency digit is one, the product bounds make the auxiliary equal to `x_{ijsk}`, so its integer domain can restrict the associated continuous cargo to integer values.

### disjunction_indicator_domains_34

For every OD pair in `\mathcal A`, `y_{ij}^{\mathrm I}` and `y_{ij}^{\mathrm{II}}` must each be zero or one. For every such pair and every competitor `h` in `\mathcal H`, `y_{ij}^{\mathrm I h}` and `y_{ij}^{\mathrm{II}h}` must each also be zero or one. The printed domain row omits the competitor quantifier; this description follows the specification’s explicit competitor scope and the scope of the competitor disjunction constraints.

### dual_nonnegativity_35

For every OD pair in `\mathcal A`, `\lambda_{ij}` must be nonnegative. This sign restriction is part of the selected formulation even though the multiplier is associated with a demand equality.

### frequency_cap_56

For every service `s` in `\mathcal S` and type `k` in `\mathcal K`, `f_{sk}` must not exceed 35. The cap applies separately to each service-type frequency and does not cap aggregate OD frequency `f_{ij}`. Its motivation is a frequency-estimation range extending no higher than 35 services per week; it does not impose additional numerical fleet, network, or operating-time data.

## Model interpretation

The model retains the specified objective, integer product auxiliaries, nonnegative demand multipliers, and individual service-type frequency cap. The disjunction constraints replace the earlier nonlinear complementarity rows; those superseded rows are not additional constraints. The specified domain convention and index bindings make the model above reconstructible under those stated readings, while the conflicting integer-domain passages remain disclosed. No numerical instance, feasibility test, or optimization result is asserted.
