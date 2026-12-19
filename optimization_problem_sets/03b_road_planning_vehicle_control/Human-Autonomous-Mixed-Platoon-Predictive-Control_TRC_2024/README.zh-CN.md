# 人车混合编队的预测控制

[English](README.md) · **简体中文**

**P0479** · 道路规划与车辆控制

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

控制器为自动车选择加速度，使领车跟踪参考车速、其余自动车协调跟驰；队尾人工车的位置预测越不确定，末端所需的安全余量越大。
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

在采样时刻 k，控制器为编队中的每辆自动驾驶车（AV）规划一段纵向加速度序列。AV 从前向后编号为 1 至 N_a。1 号车跟踪参考速度，后续各辆 AV 与紧邻前车保持速度协调，一辆人工驾驶车（HV）跟在第 N_a 辆 AV 后面。控制器最小化三项加权成本之和：所有 AV 的加速度平方、领车的参考速度误差平方，以及各对相邻 AV 的速度差平方。第一组加速度就是本次模型预测控制（MPC）更新给出的当前指令。

每个采样间隔长 T 秒。一次更新包含 N 个控制区间和 N+1 个状态时刻，其中包括 k 时刻的观测。加速度成本从 k 计至 k+N−1，两项速度成本从 k+1 计至 k+N。各辆 AV 的位置和速度均从实测值出发。控制器还掌握 HV 的当前位置和速度，以及 k−4 至 k−1 时刻 HV 和末辆 AV 各自的四个历史速度。四阶自回归外生输入模型以末辆 AV 的速度为外生输入，预测 HV 的名义速度。在区间 i，完整高斯过程（GP）使用 i−1 时刻的 HV 名义速度和末辆 AV 速度估计名义预测的误差。后验均值用于修正行驶距离，从第一个区间起，HV 位置方差每步增加该后验方差的 T² 倍。

每个状态时刻，相邻 AV 的间距都须达到给定安全距离。末辆 AV 的位置超前于 HV 预测位置均值的距离，还须在该安全距离的基础上，加上正态分位数与 HV 位置标准差的乘积。初始 HV 位置均值等于实测位置，方差为零，因此初始间距要求恰好等于给定安全距离。AV 速度界限适用于每个状态时刻，加速度界限适用于每个控制区间。

在合成算例 small_01 中，采样时刻 100 有 17 辆静止的 AV，从 0 米排至 −384 米，HV 位于 −408 米。每段初始间距为 24 米，安全距离为 20 米。六个 0.25 秒的区间对应七个状态时刻，最后一个是 106。第一次 GP 查询使用时刻 99 的实测速度对。论文 v1 的式（19a）和 v2 的式（17a）都在 k+N+1 对领车和跟随 AV 多计一次速度成本，但未给出产生该时刻速度的完整约束范围。获准采用的时域沿用作者代码的数组长度，第七个未来参考值保留在数据中，不参与计费。所附精确全局最优性结论适用于这一时域下已核验的十个合成输入。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `formulation`, `exact_lower_bound`, `objective_value`, `global_optimum_proved`, `exact_positive_convex_pivots`, `convex_stationarity_coordinates`, `horizon`, `fleet`, `training_rows`, `stages`, `posterior`, `gp_checks`, `input_sha256`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

批准的时域含 N 个控制区间、N+1 个物理状态，领车跟踪和车队同步成本计至 k+N。校验器独立检查十例的精确驻点、凸目标下界、AV 与 HV 的动力学、控制界、带滞后的 GP 查询、后验方差和概率间距。

验解需要 NumPy。大实例求解还需要 SciPy 来分解原有限时域跟踪方程，结果同时给出可行目标值和经证明的绝对误差界。

本题依赖安装命令为 `python -m pip install -r solver_code/source/requirements.txt`.

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## 论文来源

Jie Wang, Yash Vardhan Pant, Zhihao Jiang (2024). Learning-based modeling of human-autonomous vehicle interaction for improved safety in mixed-vehicle platooning control. *Transportation Research Part C: Emerging Technologies*. [DOI](https://doi.org/10.1016/j.trc.2024.104600) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
