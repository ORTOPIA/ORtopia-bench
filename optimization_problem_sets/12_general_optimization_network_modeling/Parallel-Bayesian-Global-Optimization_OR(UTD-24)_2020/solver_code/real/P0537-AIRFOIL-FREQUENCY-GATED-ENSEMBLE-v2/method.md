# P0537　风洞预测权重

实例 `P0537-AIRFOIL-FREQUENCY-GATED-ENSEMBLE-v2`　|　上下界

## 求解方法

有限次黑箱搜索与事后 Huber 共轭下界

1. 优化器仅用标量回复。以均匀分配为起点，沿每组 47 个可行方向作一次单刻度差分，用全域线性搜索、逐组有限差分与拟牛顿方向更新构造候选。每个试探向量均通过冻结查询接口，最终在 24 个相邻频率块内比较可行设计。完整去重记录随候选保存。
2. 提交候选并锁定摘要后，独立证书端才读取登记评分样本。令 w 为各组设计向量除以 4800，残差 r 为预测加权和减观测值，单位分贝。对任意 |a|≤4.266，有 Huber 损失≥2ar−a²。
3. 对专家容量使用非负乘子，对相邻频率差使用有符号乘子并扣除变化上限乘绝对值。将所有项合并，按每组单纯形取最小坐标系数，得到对任意连续可行设计成立的全域下界。乘子按比例取整后以分数精确复算，原评分尺度按登记除数恢复。
4. 最终上界来自完整标量历史中实测的最低值，原程序重放全部查询与约束。下界证书未用于搜索或回填候选。

## 结果

下界约为 2.4811715309506，上界约为 2.4932169067795，相对界宽为 0.48312587%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0537 real "P0537-AIRFOIL-FREQUENCY-GATED-ENSEMBLE-v2" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Parallel-Bayesian-Global-Optimization_OR(UTD-24)_2020/solutions/real/P0537-AIRFOIL-FREQUENCY-GATED-ENSEMBLE-v2/bounds.json"
```

输入文件 SHA-256 为 `9eff8dd63024716d6349f83f78deee62745cf9628868a1619a87f0331361ce37`。
