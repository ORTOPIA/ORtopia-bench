<a name="english"></a>

# Stochasticity and Environmental Cost Inclusion for Electric Vehicles Fast-Charging Facility Deployment

[English](#english) · [简体中文](#chinese)

**P0493** · Energy and Infrastructure

Fast-charging facility location with traffic and environmental costs

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The planner chooses station locations and charger counts, accounting for range reliability, shared road delays, charging queues and the cost of carbon monoxide emissions from gasoline vehicles.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/6](assets/mathematical_model/page-01.svg)

![Mathematical model 2/6](assets/mathematical_model/page-02.svg)

![Mathematical model 3/6](assets/mathematical_model/page-03.svg)

![Mathematical model 4/6](assets/mathematical_model/page-04.svg)

![Mathematical model 5/6](assets/mathematical_model/page-05.svg)

![Mathematical model 6/6](assets/mathematical_model/page-06.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

A transport planner must choose station locations and charger counts on a road network shared by electric and gasoline vehicles. Opening a station incurs a fixed cost. Each charger incurs an installation cost and can reduce the time drivers spend at the station. A location also affects which journeys an electric vehicle can complete within the permitted battery-depletion risk. The planner values the time of all road users and the carbon monoxide emitted by gasoline vehicles.

Tran, Keyvan-Ekbatani, Ngoduy and Watling formulate this decision as a bilevel problem in *Stochasticity and Environmental Cost Inclusion for Electric Vehicles Fast-Charging Facility Deployment* (2021), equation (23). Given a deployment and its available paths, travellers' equilibrium determines mean path flows. Those flows determine congestion, gasoline traffic and charging arrivals. The planner minimizes opening and equipment costs, the value of road and station time, and gasoline CO costs over deployments and qualifying equilibrium flows. Station time includes waiting and charging. Travellers use path availability and perceived road time for route choice. The paper treats station waiting as insignificant for that choice.

The main capacity row limits chargers at each node. Appendix A supplies the discrete count domain used in planning, and Table C.6 reports integer plans. The paper's numerical example uses Gamma driving ranges and a risk threshold of 0.05. Each of the ten synthetic benchmarks instead supplies a directed cycle, one two-link route per origin, positive electric and gasoline demand, a uniform driving range from 0 to 200, a depletion threshold of one half, a two-charger limit and link-specific Taylor expansion centers. These choices make the effects of location and equipment separately verifiable within equation (23).

The benchmark networks are directed cycles. For each candidate station plan, split each electric trip at the stations it would use and evaluate its full-journey depletion probability. Distribute the feasible path demand according to the charging and traffic model. Compare the installation cost of additional chargers with the time they save in the station queue, accounting for road costs and emissions in the complete planning objective. Report an optimal integer deployment and a numerical enclosure for the total objective.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `chargers`, `station_open`, `route_chance_with_without`, `arrivals`, `class_flows`, `link_flows`, `gas_link_flows`, `link_times`, `station_cost_options`, `waits`, `objective`, `full_count_plans_compared`, `number_of_lower_feasible_flows`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

Optimal discrete charger counts and source chance-constrained route equilibrium with an outward objective enclosure including the exponential CO cost.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


A single directed cycle has 1,000,000, 1,000,001 or 1,000,002 candidate stations. Neighboring trips use shared roads and charging infrastructure. Each station can choose one or two chargers. Validation checks range risk, traffic flows, queuing delays and emission costs. The direct decision counts for I001, I002 and I003 are at least 1,000,000, 1,000,001 and 1,000,002, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

Tran, Keyvan-Ekbatani, Ngoduy, Hajibabai (2021). Stochasticity and Environmental Cost Inclusion for Electric Vehicles Fast-Charging Facility Deployment. *Transportation Research Part E*. [DOI](https://doi.org/10.1016/j.tre.2021.102460) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

---

<a name="chinese"></a>

# Stochasticity and Environmental Cost Inclusion for Electric Vehicles Fast-Charging Facility Deployment

[English](#english) · [简体中文](#chinese)

**P0493** · 能源与基础设施

考虑交通与环境成本的快充设施选址

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

规划者选择快充站址与各站桩数，同时考虑续航可靠性、混合交通延误、充电等待以及燃油车的一氧化碳排放成本。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 6 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 6 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 6 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 6 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 6 页](assets/mathematical_model_zh/page-05.svg)

![数学模型，第 6 页，共 6 页](assets/mathematical_model_zh/page-06.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景与模型范围

交通规划者需要在电动汽车和汽油车共用的道路网络上决定在哪里建站、每站装几台充电设备。建站产生固定费用，每台设备另有安装费。增配设备可以缩短车辆在站内停留的时间。站点位置还决定电动车能否在允许的电量耗尽风险内完成行程。规划者同时考虑所有车辆的行驶时间和汽油车的一氧化碳排放成本。

Tran、Keyvan-Ekbatani、Ngoduy 和 Watling 在 2021 年论文《Stochasticity and Environmental Cost Inclusion for Electric Vehicles Fast-Charging Facility Deployment》的式（23）中将这项决策写成双层规划。给定部署方案及可用路径后，出行均衡决定平均路径流量，由此得到道路拥堵、汽油车流量和充电到达率。规划者在部署方案及其允许的均衡流量中选择总成本最低的组合。总成本包括建站与设备费用、道路和站内时间的货币价值，以及汽油车一氧化碳排放成本。站内时间包括排队和充电服务。出行者根据路径可用性和感知道路时间选择路线，论文假定站内等待对这项选择的影响可以忽略。

正文的容量约束限制每个节点的设备数量。附录 A 给出了规划中使用的离散台数取值，表 C.6 也列出了整数配置。论文数值算例采用 Gamma 续航分布，耗尽风险阈值为 0.05。本次十个合成基准实例各自给出有向环路网、从每个起点出发的唯一两路段路径、正的电动车和汽油车需求、从 0 到 200 的均匀续航分布、二分之一的风险阈值、每站两台设备的上限，以及各路段的泰勒展开点。这些设定使式（23）中的选址与设备数量效应都可以逐项核验。

基准路网为有向环。对每个候选建站方案，按实际充电节点切分电动车行程，核验整段行程的电量耗尽概率。按充电与交通模型分配可用路径的需求，比较增加设备的投资成本和缩短排队时间带来的收益，并把道路成本与排放计入完整目标。提交最优整数量的设备部署及其总目标的数值区间。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `chargers`, `station_open`, `route_chance_with_without`, `arrivals`, `class_flows`, `link_flows`, `gas_link_flows`, `link_times`, `station_cost_options`, `waits`, `objective`, `full_count_plans_compared`, `number_of_lower_feasible_flows`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

核验快充设施数量、机会约束下的交通均衡和包含一氧化碳指数成本的目标值区间。

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


一条环形交通网分别包含 1,000,000、1,000,001、1,000,002 个候选站点。相邻出行路径共享道路与充电设施。各站可选择配置一台或两台充电设备，检查器复核续航机会约束、交通流、排队时延及排放成本。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,000,000、1,000,001、1,000,002 个。

<!-- benchmark:paper-citation:start -->
## 论文来源

Tran, Keyvan-Ekbatani, Ngoduy, Hajibabai (2021). Stochasticity and Environmental Cost Inclusion for Electric Vehicles Fast-Charging Facility Deployment. *Transportation Research Part E*. [DOI](https://doi.org/10.1016/j.tre.2021.102460) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
