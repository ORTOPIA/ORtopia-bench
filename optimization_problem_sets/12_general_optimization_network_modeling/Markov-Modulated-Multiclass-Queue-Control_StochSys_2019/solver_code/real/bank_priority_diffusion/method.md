# P0467　多类别排队系统的队列份额分配与拥堵控制问题

实例 `bank_priority_diffusion`　|　参考解

## 求解方法

将共同服务率下的工作量汇总为一维状态，对候选策略求解稳态边值问题。报告数值近似的长期平均值。

## 结果

目标值为 1.9911151651105035。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0467 real "bank_priority_diffusion" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Markov-Modulated-Multiclass-Queue-Control_StochSys_2019/solutions/real/bank_priority_diffusion/reference_solution.json"
```

输入文件 SHA-256 为 `95e446b4cbed7c6cb94ae6272ac5c344cd6eb97d24e63118fef881f92bc629ef`。
