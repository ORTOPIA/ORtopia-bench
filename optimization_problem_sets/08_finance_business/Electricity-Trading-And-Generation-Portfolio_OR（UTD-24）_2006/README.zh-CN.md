# 电力企业的发电、远期交易与利润安排

[English](README.md) · **简体中文**

**P0169** · 金融与商业

能源与基础设施。在远期交易之外安排发电机组运行和出力。

**论文原名：** A Stochastic Programming Approach to Power Portfolio Optimization

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 4 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 4 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 4 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 4 页](assets/mathematical_model_zh/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

电力企业需要在给定经营条件下，为受监管用户供电，并协调自有机组、电力远期和现货交易以及天然气采购。规划跨越多个周期和峰谷时段，既要维持燃料与电力收支，也要满足机组可用性、运行要求、交易持仓和流动性限制。企业还需达到各周期利润门槛，并控制指定日期的亏损。目标是把发电、购售电和燃料安排结合起来，提高整体经营利润。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Sen, Suvrajeet; Yu, Lihua; Genc, Talat. (2006). A Stochastic Programming Approach to Power Portfolio Optimization. Operations Research, 54(1), 55–72. [DOI: 10.1287/opre.1050.0264](https://doi.org/10.1287/opre.1050.0264)

```bibtex
@article{P0169,
  author = {Sen, Suvrajeet and Yu, Lihua and Genc, Talat},
  title = {{A Stochastic Programming Approach to Power Portfolio Optimization}},
  journal = {Operations Research},
  year = {2006},
  volume = {54},
  number = {1},
  pages = {55--72},
  doi = {10.1287/opre.1050.0264},
  url = {https://doi.org/10.1287/opre.1050.0264}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.1050.0264) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.1050.0264)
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
