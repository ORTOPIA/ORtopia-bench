# 选择设施容量、直接服务与配送路径

[English](README.md) · **简体中文**

**P0414** · 仓储与供应链规划

**论文原名：** The location-or-routing problem

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 2 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 2 页](assets/mathematical_model_zh/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

服务规划者在候选设施和给定可行配送路径之间配置资源，使每位客户恰好接受一次服务。客户既可由具备资格的设施直接服务，也可由选中路径配送。规划者决定设施配置数量、路径采用情况、直接分配和出发车辆数，容量核算同时包括设施直服务需求与其出发路径需求。目标是综合权衡设施费用、路径行驶费用和直接服务距离，在满足覆盖与运力要求的条件下使加权总费用最低。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Arslan, Okan. (2021). The location-or-routing problem. Transportation Research Part B: Methodological, 147, 1–21. [DOI: 10.1016/j.trb.2021.02.010](https://doi.org/10.1016/j.trb.2021.02.010)

```bibtex
@article{P0414,
  author = {Arslan, Okan},
  title = {{The location-or-routing problem}},
  journal = {Transportation Research Part B: Methodological},
  year = {2021},
  volume = {147},
  pages = {1--21},
  doi = {10.1016/j.trb.2021.02.010},
  url = {https://doi.org/10.1016/j.trb.2021.02.010}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2021.02.010) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2021.02.010) · [www.sciencedirect.com](https://www.sciencedirect.com/science/article/pii/S0191261521000394) · [www.sciencedirect.com](https://www.sciencedirect.com/journal/transportation-research-part-b-methodological/vol/147/suppl/C)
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

每个设施都可以直接服务每个客户。任意两处设施可以交换客户，两处的容量和全部客户的覆盖要求仍然满足。车辆载重限定每条可行路线只服务一个客户。 三个大实例分别有至少 1,000,000, 1,002,001, 1,004,004 个直接决策变量。

```bash
python generator.py --scale large --service-market --size 1000 --seed 20264141 --time-limit 3600 --out generated/I001
```
