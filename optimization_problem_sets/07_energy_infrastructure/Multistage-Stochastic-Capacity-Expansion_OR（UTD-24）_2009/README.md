# 多阶段随机容量扩建规划

[简体中文](README.md) · [English](README.en.md)

**P0520** · 能源与基础设施

## 业务场景

需求和成本会随时间变化。规划者在每个情景节点决定是否投资扩容，同时选择本期运行方案。今天批准的一笔投资可以支撑多条未来情景中的运行，投资费只在批准时计入一次。一个设施在同一情景路径上可以多次扩容。

<!-- scenario-figure:start -->
## 场景图

![配电网是论文的应用示例。需求增长时增设变压器，需求平稳时可暂缓扩建。十个实例求解通用的多阶段容量扩建主模型。](assets/scene_zh.png)

配电网是论文的应用示例。需求增长时增设变压器，需求平稳时可暂缓扩建。十个实例求解通用的多阶段容量扩建主模型。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

[LaTeX 源文件](mathematical_model.tex)

本题对应作者稿第 10–11 页的一般多次扩容主问题 MP。发表版第 1275 页称其为 SV-MP。情景概率分别加权各节点的扩建费和运行费，每个节点必须选择恰好一个可行方案，方案的每一项扩容请求都须获得对应祖先节点批准。

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)
<!-- benchmark:compiled-math:end -->

## 题面与参考解

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [完整场景说明](problem_description/model_details_CN.md)

原文第 1278 页给出了配电网应用 CF-E 的潮流和径向运行约束。这里的十例研究一般扩容主模型，采用单设施、两种可同时满足需求的服务活动。小例有 31 个情景节点，大例有 65,535 个。每个原问题均有可行策略和数值相等的精确下界。小例用 Gurobi 完整展开求解，中、大例用 Gurobi 求解等价的贝尔曼线性规划，并从对偶流恢复原问题的二元策略。[十例规模、目标值与证书](data_instances/README.md)

## 复现与校验

[实例生成器](generator.py) · [求解器](solver_code/solver.py) · [校验器](solver_code/native_check.py) · [提交模板](solution_template.json)

从本题目录运行以下命令。为中、大实例加入 `--gurobi` 可重新执行等价线性规划复核。大例该步骤约需 2 GB 求解器内存。

```shell
python -m pip install -r solver_code/requirements.txt
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file regenerated/instance.json --output reproduced/solution.json
python solver_code/native_check.py --instance-file regenerated/instance.json --solution reproduced/solution.json
```

每个情景节点的扩容位按二叉树堆序从根到叶排列，每字节由低位向高位读取。每个节点都可选择请求路径上全部已批准投资的列，此时变量中的 `selector_encoding` 为 `all_granted`。要提交其他可行列，可填写 `indices_1based` 和每节点一个列号的 `indices` 数组。校验器检查全部祖先批准约束、运行需求与精确成本，再将成本与独立证书给出的下界比较。

<!-- benchmark:paper-citation:start -->
## 论文来源

Kavinesh J. Singh, Andy B. Philpott, R. Kevin Wood (2009). Dantzig-Wolfe Decomposition for Solving Multistage Stochastic Capacity-Planning Problems. *Operations Research*, 57(5), 1271–1286. [DOI](https://doi.org/10.1287/opre.1080.0678) · [机构公开存档](https://hdl.handle.net/10945/38417)
<!-- benchmark:paper-citation:end -->

[论文作者稿](paper.pdf)
