# 保护顾客隐私的动态个性化定价

[English](README.md) · **简体中文**

**P0498** · 金融与商业

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

定价器结合当前顾客特征和隐私学习模块输出的统计量报价。历史交易记录仅由学习模块读取。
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

零售商先观察顾客信息，再报价，随后才得知购买结果。报价只能使用当时可获得的信息。

<!-- benchmark:scenario-summary:end -->

## 各档任务

小中档评价给定定价规则的期望遗憾，小档使用标量特征，中档使用向量特征。大档使用依赖候选报价的特征，评价期望收入的可核验下界。

[带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [模型说明](problem_description/model_details_CN.md)

选择与实例对应的格式模板。

[小档 I003](solutions/small/I003/solution_template.json) · [中档 I004](solutions/medium/I004/solution_template.json) · [大档](solution_template.json)

[实例生成器](generator.py) · [求解代码](solver_code) · [可行性检查器](feasibility_checker)

大档求解使用 NumPy 和 Numba，读取同一目录中的 `instance.json` 和 `data.npz`。检查器逐个验证自适应报价的排除证明。计算收益下界需要评测端持有的私有需求参数。

<!-- benchmark:paper-citation:start -->
## 论文来源

Xi Chen, David Simchi-Levi, Yining Wang (2021). Privacy-Preserving Dynamic Personalized Pricing with Demand Learning. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2021.4129) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
