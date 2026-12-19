# 需求模型、定价决策与收入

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

![数学模型，第 1 页，共 4 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 4 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 4 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 4 页](assets/mathematical_model_zh/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景与模型范围

零售商销售一种库存无限的商品。每位顾客到达时，零售商先观察其个人信息，在零到一之间报价，随后才观察需求。后来的顾客可能从报价变化推断先前顾客的购买行为，因此零售商通过已完成交易的私有汇总量学习需求。经营目标是最大化期望累计收入。评价指定策略时，需要分别计算策略本身的收入、知晓需求且须遵守同样探索要求的卖家能取得的收入，以及可以自由定价的卖家能取得的收入。

所选实现采用论文第 6.1 节给出的时序。整个销售期共用一棵协方差树。对第 j 位顾客，仅当 1 ≤ j < T 时，树才在交易结束后纳入该行特征，发布截至该行的含噪总量。第一次自适应报价使用最后一位探索期顾客交易结束后的发布量，此后每次报价都使用上一期的发布量。最后一次报价读取 R_(T−1)，随后零售商记录最后一位顾客的购买结果，销售期结束。

七个中小型标量实例的顾客信息均预先固定，取值从零到一，步长为八分之一。特征等于个人信息加一后除以二。每次报价后重新抽样决定顾客是否购买，购买概率由逻辑斯蒂函数给出，可以因人而异。开头规定的探索期必须均匀随机报价。此后，只有当协方差通过严格倍增检验且估计次数尚未达到上限时，零售商才使用此前全部观测重新拟合需求。拟合目标包含高斯线性扰动，参数受半径为二的球约束。 当多个价格的截顶得分同为最大时，取其中最高的价格。

分别报告指定策略和知情卖家自由定价的期望收入，并以知情卖家为基准计算遗憾。对每条重放路径另算实际购买收入，以及由报价和购买概率得到的可预测收入。

对七个中小型标量实例逐一重放 128 条路径中的每次报价和购买。评估后续公开价格的隐私时，令相邻顾客记录使用相同的探索报价序列。分别说明公开价格的保证，以及理想独立高斯扰动下内部汇总量的隐私保证。保存的诊断轨迹包含购买和扰动记录。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)在标量实例中使用以下决策字段。`instance_id`, `input_sha256`, `status`, `d`, `T`, `T0`, `release_convention`, `price_selection`, `actions_replication_id`, `actions`, `replications`, `decision_count`, `covariance_update_count`, `mle_call_count`, `calibration`, `bounds`, `mean_bounds_by_period`, `expected_online_revenue`, `expected_regret`, `known_parameter_benchmark`, `public_price_projection_privacy_on_scalar_family`, `companion_EC1_control`, `synthetic_internal_replications`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

按因果时序使用前次发布的反馈。对七个中小型标量输入的 128 次固定种子重复核验价格、需求学习、隐私发布和相对知情卖家的遗憾；结果表示策略评价。

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## 论文来源

Xi Chen, David Simchi-Levi, Yining Wang (2021). Privacy-Preserving Dynamic Personalized Pricing with Demand Learning. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2021.4129) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## 大实例

三个大实例各是一条单商品定价轨迹，探索报价次数分别为 8,589,934,592、8,589,934,592、17,179,869,184，随后各有七次自适应报价。三个实例分别估计 1,000,003、1,020,011、1,048,576 个显式逻辑需求系数。一次顾客观测同时涉及相邻的两个属性，所有属性形成连通环。每个属性都对应实际购买及未购买记录。完整的球约束、逐坐标高斯扰动和严格行列式翻倍条件都参与求解。价格、噪声和协方差树状态均排除在直接决策数量之外。

原式的两个隐私预算均为 1，两个 δ 均为 0.025。大维度实例采用较强的正则化以保持实际使用的协方差正定。独立均匀报价和购买随机流可以逐顾客复现。对称矩阵下三角采用高斯向量的卡方半径、递归 Beta 平分和独立符号来表示，任一元素均可按种子准确重放。检查器用实际抽样的迹和 Frobenius 范数给翻倍比较及最大报价计算可验证界限，并重新读取每一次观测检查全部似然最优性条件。全矩阵没有在内存中展开。

大型输入采用原题允许的向量估计。特征矩阵为 $X=0.8 I+0.6P$，其中 $P$ 表示相邻属性的循环移位。最小奇异值至少为 0.2。每类都有人购买，也都有人未购买。每类选择翻转一项结果会改变似然梯度，所有这些变化有满秩的响应。实际三个估计的范数均严格小于 2，故半径约束允许每一坐标沿正负方向移动，双向切空间维数等于估计向量维数。每个大实例的固定种子报告列出实际收入、期望在线收入、知情卖家收入及遗憾。

大实例提交时可直接使用原生结果。使用通用模板时，将原生对象整体放入 `decisions`，去掉 `template` 并填写实际输入 SHA-256。每次调用的 `mle_calls[k].theta` 支持完整有限数值数组和已标注长度的压缩小端 float64 数组。独立复算器另行重放所有价格和购买、七次协方差比较及完整估计，给出条件期望收入、实际坐标变化和球约束残差。

```shell
python solver_code/independent_private_fit.py data_instances/large/I001/instance.json data_instances/large/I001/solution.json
```

[大实例空白提交模板](solution_template.large.json)
