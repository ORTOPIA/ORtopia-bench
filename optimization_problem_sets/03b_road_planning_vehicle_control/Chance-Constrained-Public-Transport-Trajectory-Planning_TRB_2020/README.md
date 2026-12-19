<a name="english"></a>

# Public transport trajectory planning with probabilistic guarantees

[English](#english) · [简体中文](#chinese)

**P0476** · Road Planning and Vehicle Control

Probabilistic bus speed planning between stops

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

As a bus approaches a signalized junction, measured position and speed and an uncertain traffic queue inform a planned sequence of desired speeds to the next stop. The plan accounts for timetable tracking and chance constraints.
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

A bus is approaching its next stop on an arterial it shares with other traffic. The signal timings are known, but the number of vehicles arriving at a light is random, so the back of the queue can occupy different positions at the same instant. The driver needs a desired speed now. Starting from the measured speed and position, the controller predicts at two-second intervals and balances timetable position error against desired speed. A predicted position inside a retained jam region requires zero actual speed. A position inside a retained discharge region requires the critical traffic speed. At the last prediction the bus must be at rest with an absolute position error strictly below tolerance. The controller applies the first command and plans again from the next measurement. Physical PDF p. 10, Eqs. (22)–(23), p. 11, Eqs. (24)–(28), and pp. 12–13, Eqs. (29)–(38).

In the published experiment, the next stop is 500 m away and due in 70 s, giving 35 predictions. The three lights are at 220, 370 and 470 m, each with a mean arrival rate of 550 vehicles per hour. The paper reports 1000 Monte Carlo runs. The ten frozen synthetic benchmarks instead supply one light, two possible vehicle counts per cycle, and horizons of 100 steps for small cases, 20 for medium cases and 40 for large cases. The queue-tail comparison in Eq. (31) reverses the one in Eq. (30). Use the labels, inequality directions and open endpoints of Eqs. (29)–(30) for a single prediction horizon per input. The published experiment is on physical PDF p. 14, Table 2, Fig. 7 and §5.1.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `native_status`, `status`, `runtime_seconds`, `incumbents`, `native_model`, `objective_value`, `native_bound`, `desired_speed`, `positions`, `input_sha256`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

For each released one-light update, the requests, reference positions and two count outcomes determine a convex lower-bound QP. A separate rational KKT reconstruction proves attainment after checking the original open terminal condition, speed bounds and jam/discharge implications at every sample under Eqs. (29)–(30).

Runtime requirements include gurobipy

Install this problem’s dependencies with `python -m pip install -r solver_code/source/requirements.txt`.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

Large instances solve the original trajectory QP over consecutive samples of one bus journey. Gurobi loads positions, desired velocities and transitions for all samples. The fixed-point trajectory is checked against the strict terminal window, both arrival counts and a certified objective bound. The large solver requires Gurobi, NumPy and SciPy.

<!-- benchmark:paper-citation:start -->
## Paper reference

Balázs Varga, Tamás Tettamanti, Balázs Kulcsár, Xiaobo Qu (2020). Public transport trajectory planning with probabilistic guarantees. *Transportation Research Part B: Methodological*. [DOI](https://doi.org/10.1016/j.trb.2020.06.005) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

---

<a name="chinese"></a>

# Public transport trajectory planning with probabilistic guarantees

[English](#english) · [简体中文](#chinese)

**P0476** · 道路规划与车辆控制

站间公交车速度的概率约束规划

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

公交车接近信号路口时，根据实测位置、车速和随机车队长度规划至下一站的期望车速序列，同时考虑时刻表跟踪与机会约束。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 7 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 7 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 7 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 7 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 7 页](assets/mathematical_model_zh/page-05.svg)

![数学模型，第 6 页，共 7 页](assets/mathematical_model_zh/page-06.svg)

![数学模型，第 7 页，共 7 页](assets/mathematical_model_zh/page-07.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景与模型范围

一辆公交车在混合交通干道上驶向下一站。即使路口的红绿灯时刻已知，到达路口的车辆数仍有随机性，同一盏灯前的队尾可能出现在不同位置。驾驶员需要知道此刻应采用的期望车速。控制器从实测车速和位置出发，每两秒预测一次，权衡各预测时刻的时刻表位置偏差和期望车速。若预测位置落在保留的拥堵区内，预测实际车速必须为零；若落在保留的消散区内，预测实际车速必须等于临界车速。预测终点必须完全停车，位置误差的绝对值必须严格小于容差。控制器只实施第一条指令，取得下一次测量后再规划。物理 PDF 第 10 页式 (22)–(23)、第 11 页式 (24)–(28)、第 12–13 页式 (29)–(38)。

论文的实验将下一站设在 500 米外，计划 70 秒到达，共预测 35 步。三盏灯分别位于 220、370、470 米处，各路口的平均到达率均为每小时 550 辆。论文报告了 1000 次蒙特卡洛模拟。这些是原实验设定。另有十个固定的合成算例，各含一盏灯和两种每周期到达车数，小、中、大三个档次的预测长度分别为 100、20 和 40 步。论文式 (31) 与式 (30) 在队尾比较方向上有冲突。本题依照式 (29)–(30) 的区域命名、比较方向及开端点，求每份输入的单个预测时域。原实验见物理 PDF 第 14 页表 2、图 7 与第 5.1 节。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `native_status`, `status`, `runtime_seconds`, `incumbents`, `native_model`, `objective_value`, `native_bound`, `desired_speed`, `positions`, `input_sha256`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

每例按式（29）–（30）处理一个单灯预测时域。校验器从输入重建凸二次规划的有理数 KKT 解，逐时刻核查严格终端条件、限速及两种车流的拥堵和消散约束，检验所报控制、位置与目标值。

运行依赖包括 gurobipy

本题依赖安装命令为 `python -m pip install -r solver_code/source/requirements.txt`.

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

大实例对一辆公交车的连续采样时段求解原轨迹二次规划，Gurobi 实际载入每个时段的位置、速度和状态转移。以定点数记录最终轨迹，并用严格的终点条件、两种到达车流及目标值误差界验解。大实例需要 Gurobi、NumPy 和 SciPy。

<!-- benchmark:paper-citation:start -->
## 论文来源

Balázs Varga, Tamás Tettamanti, Balázs Kulcsár, Xiaobo Qu (2020). Public transport trajectory planning with probabilistic guarantees. *Transportation Research Part B: Methodological*. [DOI](https://doi.org/10.1016/j.trb.2020.06.005) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
