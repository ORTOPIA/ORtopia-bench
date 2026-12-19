# 信号控制干道上的预测节能驾驶

[English](README.md) · **简体中文**

**P0477** · 道路规划与车辆控制

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

联网跟车利用信号配时以及前车运动信息规划加速度。前车未来位置存在不确定性，节能驾驶需同时考虑安全间距和行驶限制。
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

一辆具备 L2 级路径跟随自动化能力的汽车在前车后方驶向信号交叉口。控制器掌握既定路线和道路几何信息，观测本车后保险杠的纵向位置与车速，通过车车通信获取前车信息，通过车路通信获取信号配时。论文假设车辆在通信范围内接收信息时没有延迟或丢包。前车未来的运动具有不确定性。独立的生态驾驶策略为各种预测行驶条件提供参考轨迹。

在控制时刻 k，控制器为从 k 到 T = k + PH(k) 的每个预测阶段选择加速度，并考虑两种间距要求。在给定的红灯区间内，本车位置与预测前车位置之间必须留出拥堵停车间距。每个阶段还须按本车速度留出最小安全时距所需的距离。两种要求各自使用相应的前车位置预测方差计算安全余量。加速度有上下界，车速有上界。T 时刻的加速度还决定 T+1 时刻的状态。本次滚动决策可采用的控制指令是序列中的第一个加速度。

规划准则来自联合行驶状态不确定时的前车跟踪与生态驾驶参考跟踪，原始代价也考虑加速度。可执行模型最小化论文最终松弛后的矩对偶目标。即使车辆沿轨迹行驶，状态和加速度对应的提升变量也可以同时取零，因此解释其生态驾驶代价时需要考虑这一松弛。原文交叉项还存在维数冲突。展开两个跟踪残差，可以确定二维车辆状态如何进入修正后的四维列向量，这一处理也适用于 T 时刻。

在 small_01 中，阶段 k = 10 的观测位置和速度为 (22, 9)。预测长度 PH(k) = 14，控制器为阶段 10 至 24 规划 15 个加速度。红灯区间为 [33/2, 18]，阶段 17 和 18 需要满足红灯间距。每个阶段都需要满足安全时距，最后一个加速度产生阶段 25 的状态。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`input_sha256`, `case`, `stages`, `model`, `global_optimum_proved`, `free_control_indices_zero_based`, `lower_bound_control_indices_zero_based`, `upper_bound_control_indices_zero_based`, `terminal_control`, `root_center_decimal_rationals`, `root_box_radius`, `rigorous_local_contraction_bound`, `rigorous_center_newton_bound`, `minimum_secondary_ellipsoid_margin`, `objective_interval`, `exact_definition`, `attained_primal`, `lower_proof`, `root_validation`, `instance_id`, `status`, `native_instance_id`, `selected_model`, `verified_objective_bounds`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

本题在论文最终松弛 SDP 中按式（40）的平方残差重建交叉块。校验器按所报活跃集和根区间逐阶段重建经验矩、五个半正定块、红灯与安全间距约束及各边界梯度，用向外舍入的区间验证目标，并按所报末端控制推算后继状态。

运行依赖包括 clarabel, numpy, scipy, sympy, mpmath

本题依赖安装命令为 `python -m pip install -r solver_code/source/requirements.txt`.

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

同一辆车按 1/1024 秒的步长通过信号路段。每个预测阶段的加速度可选，位置与速度随之更新。求解器逐阶段计算鲁棒矩约束的精确支持函数，并利用全时域一阶证书核对最优性、红灯及跟车安全。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,000,000、1,000,001、1,000,002 个。

<!-- benchmark:paper-citation:start -->
## 论文来源

Shuaidong Zhao, Kuilin Zhang (2021). Online predictive connected and automated eco-driving on signalized arterials considering traffic control devices and road geometry constraints under uncertain traffic conditions. *Transportation Research Part B: Methodological*. [DOI](https://doi.org/10.1016/j.trb.2020.12.009) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
