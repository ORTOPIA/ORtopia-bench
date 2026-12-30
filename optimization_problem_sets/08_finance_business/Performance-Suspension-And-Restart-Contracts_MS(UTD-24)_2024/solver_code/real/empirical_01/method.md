# P0512　含暂停、重启和转换成本的动态合同

实例 `empirical_01`　|　参考解

## 求解方法

同折现下的总福利上包络，指数鞅给出已登记连续积分合同的可行收益下包络。

## 结果

目标值为 1506114.1413778376。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0512 real "empirical_01" --strict --solution "optimization_problem_sets/08_finance_business/Performance-Suspension-And-Restart-Contracts_MS(UTD-24)_2024/solutions/real/empirical_01/reference_solution.json"
```

输入文件 SHA-256 为 `eb077d2eee9a34424bcb97aba05cdcfb0b78a7cc37886937a2260335d3f6e672`。
