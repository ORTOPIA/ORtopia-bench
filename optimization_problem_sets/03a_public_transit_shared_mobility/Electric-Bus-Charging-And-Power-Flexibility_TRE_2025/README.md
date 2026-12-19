<a name="english"></a>

# Joint charging scheduling of electric buses and active power flexibility integration

[English](#english) · [简体中文](#chinese)

**P0481** · Public Transit and Shared Mobility

Two-stage electric bus fleet scheduling and charging dispatch

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

First, choose a minimum-purchase-cost fleet for the fixed timetable. Given that assignment, schedule terminus and overnight depot charging alongside distribution-grid dispatch and registered customers’ demand response.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/4](assets/mathematical_model/page-01.svg)

![Mathematical model 2/4](assets/mathematical_model/page-02.svg)

![Mathematical model 3/4](assets/mathematical_model/page-03.svg)

![Mathematical model 4/4](assets/mathematical_model/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

A transit operator must run every trip in a fixed timetable. It first buys the least-cost fleet capable of covering the timetable and assigns each bus a sequence of trips. The distribution-network operator then plans charging for those particular buses. A bus can use the terminal assigned to the preceding trip during a compatible layover. After its final return, it can charge at the depot until it must leave for its first trip the next service day. Two operating arrangements matter to the operator. A rating can apply to each bus connection individually, or all buses at a station can also have to share that station’s rated power.

The network operator buys electricity at scenario-dependent prices, uses available solar generation and offers payments to three aggregators for curtailing registered customers’ loads. An aggregator decides how much demand to curtail and how much to restore at other times, accounting for customer compensation and any demand left unserved. The operator seeks the lowest expected electricity and incentive cost compatible with the buses’ energy requirements, optimal aggregator responses and feeder voltage and power-flow constraints. The benchmark gives separate costs for the two charging arrangements on each fixed fleet schedule. Its ten timetables, chain feeders, impedances, profiles and scenario realizations are synthetic. Charger locations and ratings, battery parameters, demand totals and flexibility fractions draw on the paper. The paper’s 316-trip Skövde case is a separate application.

The finite costs use nonnegative curtailed and restored power. Only the aggregator to which a customer is registered can deliver that customer's curtailment or restoration, and an unregistered pair also has zero unmet energy. The paper describes registered customers and gives three disjoint groups in its case study. Its displayed bounds and payment sums do not fully encode these physical restrictions. Without nonnegativity, equal negative curtailment and restoration can drive the operator's payment arbitrarily low. Without the registration restriction, an equal positive adjustment on an unregistered pair at an arbitrarily negative offer has the same effect. The ten benchmarks apply scenario-specific solar availability at each time; the printed solar ceiling has only node and scenario indices. Zero capacitor injections supply the feeder witness. Capacitors are decisions in the paper, and the economic lower bound covers their other choices as well.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `objective`, `verified`, `certificate`, `cyclic_verified`, `cyclic_certificate`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

First-stage minimum fleet, fixed selected fleet optimum, finite-day and cyclic charging including the unmasked printed relaxation, exact positive-payment equilibrium with independently certified physical feeder and signed-slack alternative bounds.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


Bus charging and demand response share one distribution feeder. Two market factors with eight levels each give 64 joint outcomes. Registered customers can vary curtailment by node, period and market outcome under their energy budget. Each case has at least 1,520,640 direct decision variables.

<!-- benchmark:paper-citation:start -->
## Paper reference

Arsalan Najafi, Kun Gao, Hua Wang, Michal Jasinski, Omkar Parishwad, Shaohua Cui, Xiaohan Liu (2025). Joint charging scheduling of electric buses and active power flexibility integration. *Transportation Research Part E: Logistics and Transportation Review*. [DOI](https://doi.org/10.1016/j.tre.2025.104038) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

---

<a name="chinese"></a>

# Joint charging scheduling of electric buses and active power flexibility integration

[English](#english) · [简体中文](#chinese)

**P0481** · 公交与共享出行运营

电动公交车队的两阶段排班与充电调度

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

先为固定时刻表选择购置成本最低的车队，再依据该排班利用终点停站窗口和夜间车库安排充电，同时调度配电网和已登记用户的需求响应。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 5 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 5 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 5 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 5 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 5 页](assets/mathematical_model_zh/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景与模型范围

公交运营商必须完成固定时刻表中的每一个班次。运营商先以最低购车成本配置车队，确定每辆车依次执行哪些班次。配电网运营商随后依据这份具体排班安排充电。两班之间，车辆可在允许的停歇时段使用前一班次对应的终点站充电设施。末班车返回车场后，还可充电至下一运营日为执行首班而离场的时刻。充电设施有两种容量解释：一种对每个车辆充电连接分别限功率；另一种还要求同站同时充电的车辆共享该站的额定功率。

配电网运营商按各情景的市场价格购电，利用可用光伏出力，并向三家聚合商报价，购买其签约用户的负荷削减服务。聚合商考虑用户补偿和未供电补偿，自行决定削减多少负荷、在其他时段回补多少负荷。配电网运营商要在满足车辆电量要求、聚合商最优响应以及馈线电压和潮流约束的条件下，使购电与激励支付的期望成本最低。基准在每份固定排班上分别给出两种容量解释的成本。十个算例的时刻表、链式馈线、阻抗、时序曲线和情景实现均为合成数据。充电站位置及额定功率、电池参数、需求总量和负荷灵活性比例取自或参照论文。论文中的瑞典舍夫德（Skövde）316 班次案例是另一项应用。

有限成本采用如下运行条件。削减功率和回补功率均为非负量，用户只能由其登记的聚合商提供响应；未登记的聚合商与用户之间，削减、回补和未供电量均取零。论文描述了用户登记，案例中的三个用户组互不重叠；列出的功率上界和支付求和没有完整写出这两项条件。若允许削减和回补取相同负值，运营者的支付可无限下降。若未登记的用户也可有响应，则令该用户的削减和回补取相同正值，同时令报价趋向负无穷，支付同样可无限下降。十个实例逐时应用情景光伏可用率，原式的上界仅标注节点和情景。潮流可行方案选择零电容器无功注入；原文将该注入列作决策，而经济成本下界也适用于其他可选注入量。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `objective`, `verified`, `certificate`, `cyclic_verified`, `cyclic_certificate`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

先核验完成时刻表所需的最小车队，再以选定的车队检查有限日与循环充电、配电网约束、带符号的电压裕量及支付均衡。

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


车队充电计划和电网需求响应在同一馈线上协调。两个八点市场因子产生 64 种联合情形。登记用户在各节点、时段与市场情形可调节负荷削减量，并共同满足能量预算。每例至少有 1,520,640 个直接决策变量。

<!-- benchmark:paper-citation:start -->
## 论文来源

Arsalan Najafi, Kun Gao, Hua Wang, Michal Jasinski, Omkar Parishwad, Shaohua Cui, Xiaohan Liu (2025). Joint charging scheduling of electric buses and active power flexibility integration. *Transportation Research Part E: Logistics and Transportation Review*. [DOI](https://doi.org/10.1016/j.tre.2025.104038) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
