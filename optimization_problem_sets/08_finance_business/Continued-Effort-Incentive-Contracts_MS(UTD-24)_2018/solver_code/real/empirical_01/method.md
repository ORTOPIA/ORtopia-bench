# P0513　持续努力的承诺效用控制与激励支付

实例 `empirical_01`　|　上下界

## 求解方法

同折现下的总福利上包络，指数鞅给出已登记连续积分合同的可行收益下包络。

## 结果

下界约为 421643.1710667，上界约为 421647.0588235。相对界宽约为 0.000922049%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0513 real "empirical_01" --strict --solution "optimization_problem_sets/08_finance_business/Continued-Effort-Incentive-Contracts_MS(UTD-24)_2018/solutions/real/empirical_01/bounds.json"
```

输入文件 SHA-256 为 `ffc45cf4a43216fb5c2b9fa47dcaddfa4ed329a022c0334cd8e93ea65c41b19c`。
