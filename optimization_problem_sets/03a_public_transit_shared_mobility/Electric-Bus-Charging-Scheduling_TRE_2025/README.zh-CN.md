# 按分时费用安排电动公交班次与满充

[English](README.md) · **简体中文**

**P0348** · 公交与共享出行运营

能源与基础设施。联合选择车辆或飞行服务计划与补能计划，决定充电时机、时长或电量。

**论文原名：** Optimization of electric bus vehicle scheduling and charging strategies under Time-of-Use electricity price

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0348 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0348 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

公交运营者需要执行一组固定起止时刻的班次，并在车辆数量有限的情况下安排班次衔接和充电访问。车辆从满电状态出发，执行任务和空驶都会耗电，班后还须保留安全电量。每次到站充电立即开始并充至满电，必须留出赶上后续班次的时间。由于电价随时段变化，充电跨越不同时段的费用需分别累计。目标是在覆盖全部班次的同时降低车辆日固定费用和实际充电费。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Lu, Zhaoyang; Xing, Tianyi; Li, Yanfeng. (2025). Optimization of electric bus vehicle scheduling and charging strategies under Time-of-Use electricity price. Transportation Research Part E: Logistics and Transportation Review, 196, Article 104021. [DOI: 10.1016/j.tre.2025.104021](https://doi.org/10.1016/j.tre.2025.104021)

```bibtex
@article{P0348,
  author = {Lu, Zhaoyang and Xing, Tianyi and Li, Yanfeng},
  title = {{Optimization of electric bus vehicle scheduling and charging strategies under Time-of-Use electricity price}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2025},
  volume = {196},
  pages = {104021},
  doi = {10.1016/j.tre.2025.104021},
  url = {https://doi.org/10.1016/j.tre.2025.104021}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2025.104021) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2025.104021)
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


大实例在同一车队内安排两波同时发车的班次。每辆车在两波之间使用原模型规定的充电副本，检查器逐项核验电量、时刻以及跨分时电价区间的费用。decision_values 的 default_zero_named_v1 编码保留全部原注册变量，以 nonzero_values 记录非零值，其他注册坐标取零。检查器也接受完整按名提交或按原生成器坐标次序提交。
