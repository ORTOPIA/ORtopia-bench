# 高铁快递运力预留与包裹分配

[English](README.md) · **简体中文**

**P0195** · 民航、铁路与海运港口

仓储、物流、供应链。在组织铁路货运运力的同时，把不同起讫点的货单分配给列车服务。

**论文原名：** An optimization model for express delivery with high-speed railway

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

高铁快递运营商在需求和客车剩余运力尚未明确时，决定预留多少列车隔间以及是否开行候选货运列车。不同情景实现后，再把包裹分配到确认开行列车、预留运力或货运列车，也可承担拒收。方案须符合各类运力、沿线在车包裹数量和车站装卸能力；预留隔间替代对应未预留剩余运力。目标是提高扣除延误、拒收、预留及开行费用后的期望净利润。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Zhen, Lu; Fan, Tianyi; Li, Haolin; Wang, Shuaian; Tan, Zheyi. (2023). An optimization model for express delivery with high-speed railway. Transportation Research Part E: Logistics and Transportation Review, 176, Article 103206. [DOI: 10.1016/j.tre.2023.103206](https://doi.org/10.1016/j.tre.2023.103206)

```bibtex
@article{P0195,
  author = {Zhen, Lu and Fan, Tianyi and Li, Haolin and Wang, Shuaian and Tan, Zheyi},
  title = {{An optimization model for express delivery with high-speed railway}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {176},
  pages = {103206},
  doi = {10.1016/j.tre.2023.103206},
  url = {https://doi.org/10.1016/j.tre.2023.103206}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2023.103206) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2023.103206)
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
