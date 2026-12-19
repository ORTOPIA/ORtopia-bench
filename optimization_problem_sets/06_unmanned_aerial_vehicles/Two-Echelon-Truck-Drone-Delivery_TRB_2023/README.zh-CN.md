# 卡车携带无人机的两级客户配送

[English](README.md) · **简体中文**

**P0072** · 无人机

仓储、物流、供应链。安排地面卡车的配送路径或停靠点，与无人机服务的客户和飞行任务衔接。

**论文原名：** An exact algorithm for the two-echelon vehicle routing problem with drones

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0072 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0072 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

配送企业从同一场站派出搭载无人机的卡车，需要决定客户由卡车还是无人机服务、各车携带哪些无人机，以及卡车路线和无人机任务顺序。无人机只能从卡车实际停靠的客户地点出发，并须满足往返能量要求；卡车载重还包括货物、无人机和配套设备。双方的服务、发射和回收时间必须衔接，并在规定时间内完成，目标是降低卡车行驶与停靠服务等候的总时间。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Zhou, Hang; Qin, Hu; Cheng, Chun; Rousseau, Louis-Martin. (2023). An exact algorithm for the two-echelon vehicle routing problem with drones. Transportation Research Part B: Methodological, 168, 124–150. [DOI: 10.1016/j.trb.2023.01.002](https://doi.org/10.1016/j.trb.2023.01.002)

```bibtex
@article{P0072,
  author = {Zhou, Hang and Qin, Hu and Cheng, Chun and Rousseau, Louis-Martin},
  title = {{An exact algorithm for the two-echelon vehicle routing problem with drones}},
  journal = {Transportation Research Part B: Methodological},
  year = {2023},
  volume = {168},
  pages = {124--150},
  doi = {10.1016/j.trb.2023.01.002},
  url = {https://doi.org/10.1016/j.trb.2023.01.002}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2023.01.002) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2023.01.002)
<!-- benchmark:paper-citation:end -->

| 文件或目录 | 内容 |
| --- | --- |
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 单文件实例构造、求解与可行性校验 |
| [data_instances](data_instances/README.md#chinese) | 小规模 3 例、中规模 4 例、大规模 3 例及对应结果 |
| [problem_description/with_symbols](problem_description/with_symbols) | 有符号问题描述，中英文 |
| [problem_description/without_symbols](problem_description/without_symbols) | 无符号问题描述，中英文 |
| [solver_code](solver_code) | 求解器及可行性检查 |

`generator.py` 包含实例构造、求解、可行性校验代码及所需基础数据，可单独运行。运行 `python generator.py --help` 查看规模、随机种子及输出参数。请安装该题使用的第三方库，使用 Gurobi 的题目需配置许可证。


<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->

## 百万变量大实例

道路客户分布在双向环路上，均可从同一仓库到达。每辆实体卡车都可连续服务相邻的两个客户，另有两架无人机在同一车队内分配。首例数学模型有 3,016,093 个变量、3,037,381 条约束。提交支持紧凑向量和以原变量名为键的完整字典。 三个大实例分别有至少 1,002,528, 1,005,362, 1,008,200 个直接决策变量。

```bash
python generator.py --scale large --truck-network --truck-ring --size 708 --seed 20260721 --time-limit 3600 --out generated/I001
```
