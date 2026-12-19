<a name="english"></a>

# A Dynamic Ridesharing Dispatch and Idle Vehicle Repositioning Strategy with Integrated Transit Transfers

[English](#english) · [简体中文](#chinese)

**P0495** · Public Transit and Shared Mobility

Ridesharing dispatch with transit transfers and empty-vehicle relocation

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The dispatcher compares direct rides with rail-transfer options and repositions idle cars in response to demand. Passenger transfers and empty-vehicle movements serve different purposes.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/5](assets/mathematical_model/page-01.svg)

![Mathematical model 2/5](assets/mathematical_model/page-02.svg)

![Mathematical model 3/5](assets/mathematical_model/page-03.svg)

![Mathematical model 4/5](assets/mathematical_model/page-04.svg)

![Mathematical model 5/5](assets/mathematical_model/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

A mobility operator receives ride requests while its fleet is already carrying passengers, collecting them, or moving to new waiting locations. For each request, the operator can offer a car for the whole journey, a car on each side of a scheduled train, or a car on one side of the train and a walk on the other. A station choice determines which train the passenger can catch. It can also create a future request for a car in another zone. This is the operating problem studied by Ma, Rasulkhani, Chow and Klein in *A Dynamic Ridesharing Dispatch and Idle Vehicle Repositioning Strategy with Integrated Transit Transfers*. [Paper](https://doi.org/10.1016/j.tre.2019.07.002)

At each request, dispatch policy P1 updates vehicle positions, searches nearby vehicles and evaluates feasible pickup and drop-off insertions. It accounts for the remaining duration of each vehicle’s tour, the effect on its passengers, and the expected cost of a train or walking leg. The benchmark screens station pairs within each transit mode by projected time to destination, then compares the retained mode offers by cost. For walk–train–ride, the operator books the car immediately and protects the passenger’s train-to-car connection. For ride–train–ride, it books the first car, estimates the second ride from current conditions and dispatches that ride when the passenger exits the train.

After a request triggers relocation policy P2, the operator chooses where idle cars should go and which zone should serve the demand from each origin zone. It minimizes demand-weighted access time plus relocation cost, subject to fleet availability and a queue-based service requirement. Three preceding observation periods supply demand rates, service rates and demand-weighted waiting locations. Pending train exits inform expected demand. A car moving to a waiting location can take a passenger en route. The next relocation decision counts it as available only after its movement or intervening service has finished.

The benchmark provides synthetic two-zone realizations of marked Poisson demand. Replay both the updated-minus-current insertion-cost convention and the reversed subtraction printed elsewhere in the paper. For each sign, evaluate both nonnegative and strictly positive integer relocation flows. Track ordinary passengers, transfers and any induced requests through to their last movement. If a literal branch reaches an undefined service-rate estimate or has no eligible vehicle, record its stopping state and reason. Each relocation is optimized within the state reached by the dispatch rule.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `objective`, `sources`, `trajectories`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

All four source sign and transport-flow-domain branches, including literal halts, independently checked event by event and with exact per-relocation optimality or infeasibility.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Ma, Rasulkhani, Chow, Klein (2019). A Dynamic Ridesharing Dispatch and Idle Vehicle Repositioning Strategy with Integrated Transit Transfers. *Transportation Research Part E*. [DOI](https://doi.org/10.1016/j.tre.2019.07.002) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

---

<a name="chinese"></a>

# A Dynamic Ridesharing Dispatch and Idle Vehicle Repositioning Strategy with Integrated Transit Transfers

[English](#english) · [简体中文](#chinese)

**P0495** · 公交与共享出行运营

考虑公交换乘和空车调位的合乘派单

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

调度员比较直达服务与轨道换乘方案，并根据需求把空车调往合适区域。载客接驳与空车调位是两项不同决策。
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

乘客提出请求时，运营商的车辆可能正在载客、前往上车点，或驶向新的等候地点。运营商可以安排全程拼车，也可以在固定班次列车的两端各安排一段拼车，或在一端安排拼车、另一端安排步行。选择哪个车站决定了乘客能赶上哪一班车，也可能在另一个分区产生后续用车需求。Ma、Rasulkhani、Chow 和 Klein 在《A Dynamic Ridesharing Dispatch and Idle Vehicle Repositioning Strategy with Integrated Transit Transfers》中研究了这一运营问题。[论文](https://doi.org/10.1016/j.tre.2019.07.002)

每次请求到达时，派车策略 P1 更新车辆位置，在邻近车辆的剩余行程中搜索可行的上下车插入位置。它考虑车辆完成行程所需的时间、对已分配乘客的影响，以及列车和步行区段的成本。基准在每种接驳方式内按预计抵达终点的用时筛选站点对，再按成本比较保留的方式。对于“步行—列车—拼车”，运营商立即预订车辆，安排乘客在列车到站后上车。对于“拼车—列车—拼车”，运营商先预订第一辆车，根据当前状态估算第二段拼车，待乘客抵达离开站时再派车。

请求触发再定位策略 P2 后，运营商决定空闲车辆调往何处，以及各起始分区的需求由哪个分区承接。其目标是在满足车辆可用量和排队服务要求的前提下，使需求加权的接近时间与调车成本之和最小。前三个观测期提供到达率、服务率和按需求加权的等候地点，预计在列车离开站发生的拼车请求也进入需求预测。驶向等候地点的车辆可以途中接客；它完成移动或随后承接的服务后，才可重新计入后续再定位决策的空闲车辆。

基准给出双分区的标记泊松需求样本。分别重放新增路线成本减原成本的派车方式，以及论文另一处反向相减的方式。在每种符号下，分别采用非负整车流和严格正整车流。跟踪普通请求、换乘及其派生请求，直到最后一次实际移动结束。若原文字面分支出现服务率无定义或找不到可用车辆，报告停止状态和原因。在派车规则实际到达的每个状态下求解再定位问题。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `objective`, `sources`, `trajectories`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

对原文符号和运输流量取值域的四种组合分别重放事件；逐次核验空车调位的最优性或无解证明，并保留按原式终止的分支。

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## 论文来源

Ma, Rasulkhani, Chow, Klein (2019). A Dynamic Ridesharing Dispatch and Idle Vehicle Repositioning Strategy with Integrated Transit Transfers. *Transportation Research Part E*. [DOI](https://doi.org/10.1016/j.tre.2019.07.002) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
