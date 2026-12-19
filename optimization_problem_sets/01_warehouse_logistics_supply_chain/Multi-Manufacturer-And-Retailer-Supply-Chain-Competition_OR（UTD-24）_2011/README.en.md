# Supply Chain Competition with Multiple Manufacturers and Retailers

**English** · [简体中文](README.md#chinese)

**P0475** · Warehousing, Logistics and Supply Chains

Manufacturer Production, Retailer Ordering, and Wholesale Pricing Problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Manufacturers choose production quantities and retailers order before demand is known. Each product has a common wholesale price that balances aggregate production and orders while the firms pursue their own profits.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/3](assets/mathematical_model/page-01.svg)

![Mathematical model 2/3](assets/mathematical_model/page-02.svg)

![Mathematical model 3/3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

**Scenario and model scope**

Multiple manufacturers compete in production quantities to supply multiple products to competing retailers. Retailers choose product order quantities before uncertain consumer demand is realized. Product and retailer differentiation affect demand, while retailer risk aversion affects ordering decisions. Manufacturer costs, retailer preferences, and demand sensitivities may differ. For any given product, all manufacturers receive the same wholesale price.

The model is an equilibrium problem with equilibrium constraints, comprising one mathematical program with equilibrium constraints for each manufacturer. Every manufacturer maximizes its own profit while holding rival manufacturers’ production fixed and anticipating retailer responses and wholesale market clearing. An equilibrium must solve all manufacturer problems simultaneously, using one common retailer order vector and one common wholesale price vector.

**Sets and indices**

- `M` is the positive integer number of manufacturers. Manufacturer indices `i` and `k` range from one through `M` when indexing production vectors or aggregating manufacturer supply.
- `N` is the positive integer number of retailers. Retailer indices `j` and `l` range from one through `N`. Cross-retailer blocks are defined for every ordered pair of distinct retailers.
- `P` is the positive integer number of products. In `x_{jk}` and `p_{jk}`, `k` indexes products from one through `P`, rather than manufacturers.
- `r` indexes the stacked retailer-product coordinates. Stacking lists all `P` products of the first retailer, followed by all products of the second retailer, and continues through retailer `N`. The position of a retailer-product pair is obtained by counting all products belonging to preceding retailers and then adding that product’s position within its retailer.

**Parameters and derived quantities**

- `c_i` is manufacturer `i`’s fixed unit production cost vector, containing one finite real entry per product. Costs may differ across manufacturers. There is no universal nonnegativity restriction on these data.
- `a_j` is retailer `j`’s fixed inverse-demand intercept vector, containing one finite real entry per product. Its product entries are `a_{jk}`. The vector `\hat{a}` stacks all `a_j` in retailer-major order. These intercepts represent retail prices at zero supply when the demand shock is one. They have no general sign restriction.
- `H_j` is retailer `j`’s own-retailer demand-sensitivity block, with `P` rows and `P` columns. `G_{jl}` is the corresponding cross-retailer block describing the effect of retailer `l`’s orders on retailer `j`’s prices. Its row identifies the affected product, and its column identifies the ordered product producing the effect. All entries are finite real numbers. Blocks for opposite ordered retailer pairs are distinct data. No universal entrywise sign, symmetry, equality, or transpose relationship is imposed.
- `\hat{B}` is the assembled inverse-demand sensitivity matrix. Its diagonal block for retailer `j` is `H_j`, and its block in retailer row `j` and retailer column `l` is `G_{jl}` whenever the retailers differ. It has one row and one column for every retailer-product pair. `\hat{B}_{j\bullet}` denotes its entire block row for retailer `j`.
- `\hat{H}` has the same dimensions and ordering as `\hat{B}`. Its diagonal blocks are the corresponding `H_j`, and every off-diagonal block is zero. Both assembled matrices are derived from the sensitivity blocks, rather than independently chosen data.
- `\epsilon` is one common, strictly positive scalar random shock affecting all retailer-product prices. Its mean is one, and its finite standard deviation is `\sigma`. The parameter `\sigma` is nonnegative. No particular probability distribution is specified.
- `\gamma_j` is retailer `j`’s finite, nonnegative risk-aversion coefficient. Zero represents risk neutrality.
- `\eta_j` is a derived constant obtained by subtracting the product of `\gamma_j` and `\sigma` from one. For every retailer, that product must be strictly below one, making `\eta_j` strictly positive and no greater than one. If either `\gamma_j` or `\sigma` is zero, `\eta_j` is exactly one. When `\sigma` is zero, any finite nonnegative `\gamma_j` is permitted. There is no artificial positive lower bound on `\eta_j`.
- `\hat{q}` is a price-dependent expression with one block per retailer. Construct its block for retailer `j` by dividing each component of `v` by `\eta_j` and subtracting the corresponding component of `a_j`. It is neither independent fixed data nor an independent decision variable.

**Assumption 5.1**

The sum of `\hat{B}` and `\hat{H}` must be positive definite. Specifically, for every nonzero real vector of the appropriate dimension, the inner product of that vector with its image under this matrix sum must be strictly positive. This is an input admissibility premise, not a constraint on production or orders.

For potentially nonsymmetric matrices, the premise concerns positive definiteness of the symmetric part; it does not impose symmetry on the original matrices. It implies positive definiteness of every `H_j`. Positive semidefiniteness is insufficient, and no fixed artificial eigenvalue margin is specified.

**Decision variables and coordinate views**

- `y_i` is manufacturer `i`’s continuous production vector, with one component per product. Every component is nonnegative and has no finite upper bound. All manufacturers’ production vectors are endogenous in the equilibrium, although only `y_i` can vary in manufacturer `i`’s unilateral production decision.
- `\hat{x}` is the single common continuous retailer order vector, with one component per retailer-product pair. Its components are nonnegative and have no finite upper bounds. `x_j` is its retailer `j` block, and `x_{jk}` is that retailer’s order of product `k`. These are coordinate views of the common vector, not separate copies.
- `v` is the single common continuous wholesale price vector, with one component per product, denoted `v_k`. Its components have neither sign restrictions nor finite bounds. It is endogenous and determined implicitly through market clearing and retailer equilibrium.

The random retail price vectors `p_j` and `\hat{p}`, and their components `p_{jk}`, are demand outcomes rather than additional independent optimization decisions.

**Demand, timing, and retailer preferences**

To obtain retailer `j`’s deterministic retail-price coefficient, start with `a_j`, subtract the action of `H_j` on `x_j`, and subtract the action of `G_{jl}` on `x_l` for every other retailer `l`. A block acts on an order vector by multiplying each entry in an output-product row by the corresponding input-product order and adding across all `P` products. Equivalently, the stacked coefficient is obtained by subtracting the action of `\hat{B}` on `\hat{x}` from `\hat{a}`.

Multiply every component of this coefficient by the same realization of `\epsilon` to obtain the realized retail prices. The vector `p_j` contains retailer `j`’s prices, with `p_{jk}` identifying product `k`; `\hat{p}` stacks the retailer price vectors. Because the shock has mean one, the deterministic coefficient is also the expected retail price vector.

Retailer `j`’s wholesale expenditure is obtained by multiplying its orders by the corresponding components of `v` and adding across products. Its random profit is realized retail revenue less this expenditure. Production, wholesale prices, and retailer orders are determined before the shock is realized, so manufacturer profits are deterministic.

For given `v` and fixed orders of other retailers, the specified retailer preference chooses nonnegative `x_j` to maximize expected profit less a risk penalty. Expected retail revenue is obtained by weighting the deterministic retail-price coefficient by the corresponding orders and adding across products. The penalty is this same quantity-weighted coefficient multiplied by `\gamma_j` and `\sigma`. Equivalently, the stated preference maximizes expected retail revenue multiplied by `\eta_j`, less wholesale expenditure. These preferences describe the retailer response represented by the complementarity constraints; they are not additional manufacturer objectives.

Two qualifications are retained. The specified standard-deviation term uses the quantity-weighted retail-price coefficient multiplied by `\sigma`, without an absolute value or a restriction requiring that coefficient to be nonnegative. Also, the selected retailer residual uses twice the action of `H_j` even when `H_j` is nonsymmetric. No symmetry assumption or transpose correction is added. Retaining these conventions does not establish consistency of their preference interpretation for every permitted input.

**Individual manufacturer objectives**

For every manufacturer `i` from one through `M`, maximize that manufacturer’s deterministic profit. For each of the `P` products, subtract the corresponding component of `c_i` from the wholesale price in `v`, multiply the resulting unit margin by the corresponding production component in `y_i`, and add across products.

Manufacturer `i`’s mathematical problem ranges over `y_i`, `\hat{x}`, and `v`, with every rival production vector `y_k` held fixed. Production is its free economic choice; the associated orders and wholesale prices must satisfy the retailer response and clearing conditions. The complete equilibrium requires all individual objectives to be globally optimized simultaneously. It has no aggregate manufacturer-profit objective or priority ordering among manufacturers.

**Wholesale market clearing**

In every manufacturer block `i`, and separately for each of the `P` products, total manufacturer production must equal total retailer orders. Aggregate the corresponding components of `y_k` over all manufacturers `k`, and require that total to equal the aggregate of the corresponding components of `x_j` over all retailers `j`.

This is the same shared clearing condition across the coupled problems. In manufacturer `i`’s unilateral optimization, its own production can change while all rival production remains fixed. The condition connects production to the orders supported by wholesale prices.

**Nonnegative retailer orders**

For every stacked component `r`, the order component `\hat{x}_r` must be nonnegative in every manufacturer block. Equivalently, each `x_{jk}` must be nonnegative for every retailer `j` and product `k`. This specifies the retailer order domain and can be represented by variable lower bounds. It imposes no finite upper bound.

**Nonnegative retailer complementarity residual**

In every manufacturer block, every stacked retailer-product component of the retailer residual must be nonnegative. Construct the stacked residual by starting with `\hat{q}`, adding the action of `\hat{B}` on `\hat{x}`, and adding the action of `\hat{H}` on `\hat{x}`.

More explicitly, for retailer `j`, divide `v` componentwise by the scalar `\eta_j`, subtract `a_j`, add twice the action of `H_j` on `x_j`, and add the action of `G_{jl}` on `x_l` for each retailer `l` distinct from `j`. Require every product component of the resulting block to be nonnegative. The wholesale-price part must be recomputed from the current `v`. The doubled own-retailer contribution is retained exactly, including for nonsymmetric `H_j`.

Together with the order domain and componentwise complementarity, this condition defines the selected retailer response.

**Retailer componentwise complementarity**

For every stacked component `r` in every manufacturer block, at least one of `\hat{x}_r` and its matching retailer residual component must be zero. Both quantities must also satisfy their preceding nonnegativity requirements.

A strictly positive order therefore requires a zero residual, while a strictly positive residual requires a zero order. Both may be zero. This requirement applies separately to each retailer-product pair and enforces exact complementarity, without a positive tolerance or an approximation replacing it.

**Nonnegative manufacturer production**

For each manufacturer `i`, every product component of `y_i` must be nonnegative in that manufacturer’s problem. Consequently, all manufacturer production vectors are nonnegative at equilibrium. These conditions may be represented by variable lower bounds, and no finite production upper bounds are specified.

**Simultaneous manufacturer optimality**

Evaluate all manufacturers at one common candidate consisting of their production vectors, the shared `\hat{x}`, and the shared `v`. For each manufacturer `i`, hold every rival production vector `y_k` fixed at its candidate value and consider every feasible unilateral deviation.

Denote the deviating manufacturer’s production by `\widetilde y_i`, the associated stacked retailer orders by `\widetilde{\hat{x}}`, their retailer blocks by `\widetilde x_j`, and the associated wholesale prices by `\widetilde v`. These symbols distinguish alternatives used in a best-response comparison; they are not additional common equilibrium copies.

Each deviation must satisfy productwise market clearing between the deviating manufacturer’s production plus fixed rival production and all deviating retailer orders. Deviating production and retailer orders must be nonnegative. Recompute `\hat{q}` using `\widetilde v`, and apply the same residual nonnegativity and componentwise complementarity requirements to `\widetilde{\hat{x}}`, using the unchanged demand and risk parameters.

Manufacturer `i`’s profit at the common candidate must be at least as large as its profit at every such feasible deviation. Deviation profit is calculated from `\widetilde v`, `\widetilde y_i`, and the same `c_i`, using the individual objective described above. This global best-response requirement must hold for every manufacturer simultaneously. Common feasibility or local stationarity alone does not satisfy it.

**Interpretation and implementation limits**

Under Assumption 5.1, the stated retailer-response result gives a unique solution of the retailer complementarity system for a fixed `v`. This does not establish existence or uniqueness of the complete asymmetric manufacturer–retailer equilibrium.

Each manufacturer’s fixed-rivals problem admits an exact nonconvex quadratically constrained quadratic representation, including exact componentwise complementarity. That representation does not encode simultaneous global manufacturer optimality. No verified exact general Gurobi formulation enforcing the complete equilibrium is supplied. Numerical examples and restricted witness constructions do not restrict or replace the general model described here.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `actions`, `certificates`, `actions_format`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

Wholesale prices, quantities and retailer orders constitute a simultaneous equilibrium. Each manufacturer’s unilateral deviations are checked on the generated diagonal-demand family.

Runtime requirements include Python 3.10+ (standard library)

The large cases model one wholesale market for a single product. For zero-based retailer $j$, $d_j=[3N+(aj+b)\bmod N]/(8N)$ with `retailer_stride` and `retailer_offset` as $a,b$. The two risk coefficients alternate from `risk_offset`, $\eta_j=1-\sigma\gamma_j$, and $H_{jj}=1/(2\eta_jd_j)$ with zero cross terms. Each retailer faces the same clearing price. Large-instance solving and checking require NumPy.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Elodie Adida, Victor DeMiguel (2011). Supply Chain Competition with Multiple Manufacturers and Retailers. *Operations Research*. [DOI](https://doi.org/10.1287/opre.1100.0863) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
