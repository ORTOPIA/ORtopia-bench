# 按交叉商品群偏好选择销售商品

[English](README.md) · **简体中文**

**P0095** · 金融与商业

**论文原名：** Constrained Assortment Optimization Under the Cross-Nested Logit Model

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

零售商需要从候选商品中选择上架组合，同时满足给定的成本或资源限制。顾客偏好由多个可以交叉关联的商品群描述，同一商品可能影响不同群体的吸引力，因此商品之间的组合关系会影响选择。零售商采用事先给定的分段偏好评估方式，衡量不同上架方案的价值，希望在经营条件允许的范围内，找到评价更高的商品组合。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Le, Cuong; Mai, Tien. (2024). Constrained Assortment Optimization Under the Cross-Nested Logit Model. Production and Operations Management, 33(10), 2073–2090. [DOI: 10.1177/10591478241263857](https://doi.org/10.1177/10591478241263857)

```bibtex
@article{P0095,
  author = {Le, Cuong and Mai, Tien},
  title = {{Constrained Assortment Optimization Under the Cross-Nested Logit Model}},
  journal = {Production and Operations Management},
  year = {2024},
  volume = {33},
  number = {10},
  pages = {2073--2090},
  doi = {10.1177/10591478241263857},
  url = {https://doi.org/10.1177/10591478241263857}
}
```

来源：[DOI / 出版页](https://doi.org/10.1177/10591478241263857) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1177/10591478241263857)
<!-- benchmark:paper-citation:end -->

| 文件或目录 | 内容 |
| --- | --- |
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 单文件实例构造、求解与可行性校验 |
| [data_instances](data_instances/README.md#chinese) | 小规模 3 例、中规模 4 例、大规模 3 例，另有 [3 个中大型冷启动输入](data_instances/medium_large/README.md)，含 1 万至 20 万个二元变量 |
| [empirical_data](empirical_data/mark_vend_542/README.md) | Mark Vend 零售货盘，542 个市场观测，15,740 个商品选择与 9 个分段标志 |
| [Gurobi · 3,600 s](../../../benchmarks/gurobi-3600s/README.md) | 1、8、16 线程冷启动轨迹与独立验解 |
| [problem_description/with_symbols](problem_description/with_symbols) | 有符号问题描述，中英文 |
| [problem_description/without_symbols](problem_description/without_symbols) | 无符号问题描述，中英文 |
| [solver_code](solver_code) | 求解器及可行性检查 |

`generator.py` 包含实例构造、求解、可行性校验代码及所需基础数据，可单独运行。运行 `python generator.py --help` 查看规模、随机种子及输出参数。请安装该题使用的第三方库，使用 Gurobi 的题目需配置许可证。


大实例 I001 的 [Gurobi 对照](gurobi_baseline.py)采用一小时预算。可在题目录运行 `python gurobi_baseline.py data_instances/large/I001/instance.json NEW_REPORT.json --seconds 3600 --focus-feasibility --solution NEW_SOLUTION.json`。默认和最高预算均为 3600 秒。先前的 1800 秒运行单列为历史对照。

<!-- benchmark:standard-submission:start -->
中大型和大型异质选品实例使用[选品模板](solution_template.large.json)，早期实例使用[原模板](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
