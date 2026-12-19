<a name="english"></a>

# Supply Chain Competition with Multiple Manufacturers and Retailers

[English](#english) · [简体中文](#chinese)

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

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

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

---

<a name="chinese"></a>

# Supply Chain Competition with Multiple Manufacturers and Retailers

[English](#english) · [简体中文](#chinese)

**P0475** · 仓储、物流、供应链

制造商生产、零售商订货与批发定价问题

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

各制造商分别决定各产品的产量，零售商在需求揭晓前订货。每种产品通过共同批发价使总产量与总订货量相等，各方分别优化自身利润。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 4 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 4 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 4 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 4 页](assets/mathematical_model_zh/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景与模型范围

**场景与模型范围**

多个制造商通过产量竞争向多个零售商供应多种产品，零售商则通过订货量竞争满足消费者需求。零售商在需求不确定性实现之前确定各产品的订货量。产品差异和零售商差异影响需求，零售商的风险厌恶程度影响订货决策。制造商的成本、零售商的偏好以及需求敏感度均可存在差异。对于同一种产品，所有制造商获得相同的批发价格。

该模型是一个带均衡约束的均衡问题，由每个制造商各自的带均衡约束的数学规划共同构成。每个制造商在保持其他制造商产量不变的条件下，预期零售商的反应和批发市场出清结果，并最大化自身利润。均衡必须同时满足所有制造商的最优决策要求，且所有制造商使用同一个零售商订货向量和同一个批发价格向量。

**集合与索引**

- `M` 是制造商数量，为正整数。当用于标识产量向量或汇总制造商供给时，制造商索引 `i` 和 `k` 从一取到 `M`。
- `N` 是零售商数量，为正整数。零售商索引 `j` 和 `l` 从一取到 `N`。每一对不同零售商组成的有序对都有对应的跨零售商需求敏感度分块。
- `P` 是产品数量，为正整数。在 `x_{jk}` 和 `p_{jk}` 中，`k` 表示从一到 `P` 的产品索引，而非制造商索引。
- `r` 表示堆叠向量中的零售商与产品组合位置。排列顺序为先列出第一个零售商的全部 `P` 种产品，再列出第二个零售商的全部产品，依次排列至零售商 `N`。某个零售商与产品组合的位置，由其前面所有零售商的产品数量加上该产品在本零售商内部的位置确定。

**参数与派生量**

- `c_i` 是制造商 `i` 的固定单位生产成本向量，每种产品对应一个有限实数分量。不同制造商的成本可以不同，模型没有对这些数据统一施加非负要求。
- `a_j` 是零售商 `j` 的固定逆需求截距向量，每种产品对应一个有限实数分量，其产品分量记为 `a_{jk}`。`\hat{a}` 按零售商优先顺序堆叠全部 `a_j`。这些截距表示零售供给为零且需求冲击取值为一时的零售价格，没有一般性的符号限制。
- `H_j` 是零售商 `j` 的自身需求敏感度分块，具有 `P` 行和 `P` 列。`G_{jl}` 是跨零售商需求敏感度分块，描述零售商 `l` 的订货量对零售商 `j` 的价格产生的影响。分块的行对应受到影响的产品，列对应产生影响的订货产品。所有元素均为有限实数。方向相反的零售商有序对对应不同的输入分块。模型没有统一要求分块元素具有特定符号，也没有统一要求分块对称、相等或互为转置。
- `\hat{B}` 是组装后的逆需求敏感度矩阵。零售商 `j` 对应的对角分块为 `H_j`；当零售商不同时，零售商行 `j`、零售商列 `l` 对应的分块为 `G_{jl}`。矩阵的每一行和每一列分别对应一个零售商与产品组合。`\hat{B}_{j\bullet}` 表示零售商 `j` 对应的整个分块行。
- `\hat{H}` 与 `\hat{B}` 具有相同的维度和排列顺序。其对角分块为相应的 `H_j`，所有非对角分块均为零。这两个组装矩阵由需求敏感度分块派生，不是独立选取的数据。
- `\epsilon` 是作用于全部零售商和全部产品价格的同一个严格为正的标量随机冲击。其均值为一，有限标准差为 `\sigma`。参数 `\sigma` 非负，模型不指定具体的概率分布。
- `\gamma_j` 是零售商 `j` 的有限、非负风险厌恶系数。取零时表示风险中性。
- `\eta_j` 是派生常数，其计算方法是用一减去 `\gamma_j` 与 `\sigma` 的乘积。对于每个零售商，该乘积必须严格小于一，因此 `\eta_j` 严格为正且不大于一。当 `\gamma_j` 或 `\sigma` 为零时，`\eta_j` 恰好为一。当 `\sigma` 为零时，允许 `\gamma_j` 取任意有限非负值。模型没有人为规定 `\eta_j` 的固定正下限。
- `\hat{q}` 是依赖批发价格的表达式，每个零售商对应一个分块。构造零售商 `j` 的分块时，将 `v` 的各分量分别除以 `\eta_j`，再减去 `a_j` 的对应分量。它既不是独立的固定数据，也不是独立的决策变量。

**Assumption 5.1：输入正定性前提**

`\hat{B}` 与 `\hat{H}` 相加得到的矩阵必须正定。具体而言，对于任意维度匹配的非零实向量，该向量与上述矩阵作用于它所得到的向量之间的内积必须严格为正。这是输入数据的适用性前提，不是对产量或订货量施加的决策约束。

对于可能非对称的矩阵，该前提等价于要求其对称部分正定，并不要求原矩阵本身对称。该前提还意味着每个 `H_j` 都正定。半正定不足以满足要求，模型也没有规定人为固定的特征值裕量。

**决策变量与分量视图**

- `y_i` 是制造商 `i` 的连续产量向量，每种产品对应一个分量。各分量均非负，且没有有限上界。所有制造商的产量都是均衡中的内生变量，但在制造商 `i` 单方面调整生产决策时，只有其自身的 `y_i` 可以改变。
- `\hat{x}` 是唯一共享的连续零售商订货向量，每个零售商与产品组合对应一个分量。各分量均非负，且没有有限上界。`x_j` 是其中零售商 `j` 的分块，`x_{jk}` 是该零售商对产品 `k` 的订货量。这些符号表示共享向量的分量视图，不是额外的变量副本。
- `v` 是唯一共享的连续批发价格向量，每种产品对应一个分量，记为 `v_k`。其分量没有符号限制，也没有有限上下界。批发价格是内生的，由市场出清与零售商均衡共同隐式确定。

随机零售价格向量 `p_j` 和 `\hat{p}` 以及价格分量 `p_{jk}` 是需求关系产生的结果，不是额外的独立优化决策。

**需求、决策时序与零售商偏好**

构造零售商 `j` 的确定性零售价格系数时，以 `a_j` 为起点，减去 `H_j` 对 `x_j` 的作用结果，再对每个其他零售商 `l`，减去 `G_{jl}` 对 `x_l` 的作用结果。一个分块作用于订货向量时，对每个输出产品，将该行各元素分别乘以对应输入产品的订货量，再对全部 `P` 种产品求和。等价地，整体价格系数由 `\hat{a}` 减去 `\hat{B}` 对 `\hat{x}` 的作用结果得到。

将该价格系数的每个分量乘以同一次 `\epsilon` 实现值，即得到实际零售价格。`p_j` 包含零售商 `j` 的各产品价格，`p_{jk}` 表示其中产品 `k` 的价格，`\hat{p}` 则堆叠全部零售商价格向量。由于冲击的均值为一，该确定性系数也是期望零售价格向量。

零售商 `j` 的批发采购支出由各产品订货量乘以 `v` 的相应分量后加总得到。其随机利润为实际零售收入减去批发采购支出。产量、批发价格和零售商订货量都在冲击实现之前确定，因此制造商利润是确定性的。

在给定 `v` 并固定其他零售商订货量的条件下，规定的零售商偏好通过选择非负的 `x_j`，最大化期望利润扣除风险惩罚后的值。期望零售收入由确定性零售价格系数与相应订货量逐项相乘后，对全部产品加总得到。风险惩罚为上述按订货量加权的系数再乘以 `\gamma_j` 和 `\sigma`。等价地，该偏好最大化经 `\eta_j` 缩放的期望零售收入减去批发采购支出。这些偏好描述互补约束所代表的零售商反应，不构成额外的制造商目标。

这里保留两项限定。规定的标准差项直接使用按订货量加权的零售价格系数乘以 `\sigma`，没有绝对值，也没有要求该加权系数非负的限制。此外，选定的零售商残差使用 `H_j` 作用结果的两倍，即使 `H_j` 非对称也保持这一规定，不增加对称性假设或转置修正。保留这些规定，并不意味着已经证明其偏好解释对所有允许输入都具有数学一致性。

**各制造商的目标**

对于从一到 `M` 的每个制造商 `i`，最大化其自身的确定性利润。对全部 `P` 种产品，分别用 `v` 中的批发价格减去 `c_i` 中的对应单位成本，将所得单位利润乘以 `y_i` 中的对应产量，再对所有产品加总。

制造商 `i` 的数学优化问题涉及 `y_i`、`\hat{x}` 和 `v`，而其他制造商的所有产量向量 `y_k` 均保持固定。产量是该制造商自主选择的经济决策；相应的订货量和批发价格必须满足零售商反应与市场出清条件。完整均衡要求所有制造商的个体目标同时达到全局最优，不设置制造商利润总和目标，也不对制造商目标安排优先级。

**Wholesale market clearing — 批发市场出清**

在每个制造商 `i` 的约束块中，对全部 `P` 种产品分别要求制造商总产量等于零售商总订货量。将所有制造商 `k` 的 `y_k` 中对应产品的分量加总，并要求该总量等于所有零售商 `j` 的 `x_j` 中对应产品分量的总量。

各耦合问题共享同一个市场出清条件。在制造商 `i` 的单方面优化中，其自身产量可以改变，其他制造商的产量保持不变。该条件将生产数量与批发价格所支持的零售订货数量连接起来。

**Nonnegative retailer orders — 零售商订货量非负**

对于每个堆叠位置 `r`，在每个制造商约束块中，订货分量 `\hat{x}_r` 都必须非负。等价地，对于每个零售商 `j` 和每种产品 `k`，`x_{jk}` 都必须非负。该条件规定零售订货量的取值范围，可以通过变量下界表达，不施加有限上界。

**Nonnegative retailer complementarity residual — 零售商互补残差非负**

在每个制造商约束块中，零售商残差的每个零售商与产品组合分量都必须非负。构造堆叠残差时，以 `\hat{q}` 为起点，加上 `\hat{B}` 对 `\hat{x}` 的作用结果，再加上 `\hat{H}` 对 `\hat{x}` 的作用结果。

具体到零售商 `j`，将 `v` 的各分量除以标量 `\eta_j`，减去 `a_j`，加上 `H_j` 对 `x_j` 作用结果的两倍，并对每个不同于 `j` 的零售商 `l`，加上 `G_{jl}` 对 `x_l` 的作用结果。所得分块的每个产品分量都必须非负。其中与批发价格有关的部分必须根据当前的 `v` 重新计算。自身需求敏感度分块的作用结果始终取两倍，包括 `H_j` 非对称的情形。

该条件与订货量非负及逐分量互补条件共同定义选定的零售商反应。

**Retailer componentwise complementarity — 零售商逐分量互补**

对于每个制造商约束块中的每个堆叠位置 `r`，`\hat{x}_r` 与其对应的零售商残差分量至少有一个必须为零。两者同时必须满足前述非负要求。

因此，严格为正的订货量要求相应残差为零，严格为正的残差要求相应订货量为零，两者也可以同时为零。该要求分别适用于每个零售商与产品组合，实施精确的互补关系，不以正容差或近似条件替代。

**Nonnegative manufacturer production — 制造商产量非负**

对于每个制造商 `i`，其优化问题中的 `y_i` 在每种产品上的分量都必须非负。因此，均衡中的所有制造商产量向量均非负。这些条件可以通过变量下界表达，模型没有规定有限的产量上界。

**Simultaneous manufacturer optimality — 制造商同时最优**

使用同一个候选均衡评价所有制造商，该候选由全部制造商产量向量、共享的 `\hat{x}` 和共享的 `v` 构成。对于每个制造商 `i`，将其他制造商的所有产量向量 `y_k` 固定在候选值，并考虑每一种可行的单方面偏离。

将偏离时该制造商的产量记为 `\widetilde y_i`，相应的堆叠零售商订货向量记为 `\widetilde{\hat{x}}`，其中的零售商分块记为 `\widetilde x_j`，相应批发价格记为 `\widetilde v`。这些符号仅用于区分最优反应比较中的替代方案，不是额外的公共均衡变量副本。

每一种偏离都必须逐产品满足市场出清，即偏离制造商的产量加上固定的其他制造商产量，与偏离后的零售商订货总量一致。偏离后的产量和订货量都必须非负。使用 `\widetilde v` 重新计算 `\hat{q}`，并在需求和风险参数保持不变的条件下，对 `\widetilde{\hat{x}}` 施加相同的残差非负与逐分量互补要求。

制造商 `i` 在公共候选均衡处的利润，必须不低于每一种此类可行偏离带来的利润。偏离利润使用 `\widetilde v`、`\widetilde y_i` 和原有的 `c_i`，按照前述个体目标的方式计算。所有制造商必须同时满足这一全局最优反应要求。仅有共同可行性或局部驻点条件不足以满足该要求。

**解释与实现范围**

在 Assumption 5.1 下，所述零售商反应结论保证：给定 `v` 时，零售商互补系统具有唯一解。该结论不能据此确立完整非对称制造商与零售商均衡的存在性或唯一性。

对于固定其他制造商产量的单个制造商问题，可以采用精确的非凸二次约束二次规划表示，其中包含精确的逐分量互补条件。这种表示并未编码所有制造商同时达到全局最优的要求。现有材料没有提供能够精确实施完整一般均衡的、经过验证的 Gurobi 模型。数值示例和受限的均衡见证构造不限制或替代这里描述的一般模型。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `actions`, `certificates`, `actions_format`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

核验各制造商的单边偏离，以及零售商的订货互补条件。十个输入采用对角需求结构，结果是同时均衡。

运行依赖包括 Python 3.10+ (standard library)

大实例保留一个产品的共同批发市场。设零售商编号为 $j=0,\ldots,N-1$，其需求权重为 $d_j=[3N+(aj+b)\bmod N]/(8N)$，其中 $a,b$ 分别是实例中的 `retailer_stride` 和 `retailer_offset`。风险参数按 `risk_offset` 在两档间交替，$\eta_j=1-\sigma\gamma_j$，需求矩阵的对角元为 $H_{jj}=1/(2\eta_jd_j)$，交叉项为零。所有零售商共用一个批发价格。大实例求解与验解需要 NumPy。

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## 论文来源

Elodie Adida, Victor DeMiguel (2011). Supply Chain Competition with Multiple Manufacturers and Retailers. *Operations Research*. [DOI](https://doi.org/10.1287/opre.1100.0863) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
