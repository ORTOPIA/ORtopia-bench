# P0534　随机利率与波动率下的行权

实例 `P0534-TSLA-CBOE-20230825-SEP01-PUT`　|　最优解

## 求解方法

以精确有理数从全部末端路径倒推，在每个未行权的历史比较立即行权和条件延续价值。已行权分支的后继决策清零。

## 结果

目标值为 9.213106947935424。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。

```sh
python "optimization_problem_sets/08_finance_business/American-Put-With-Stochastic-Rates-And-Volatility_OR(UTD-24)_2010/solver_code/real/P0534-TSLA-CBOE-20230825-SEP01-PUT/optimize_real.py" "optimization_problem_sets/08_finance_business/American-Put-With-Stochastic-Rates-And-Volatility_OR(UTD-24)_2010/data_instances/real/P0534-TSLA-CBOE-20230825-SEP01-PUT/instance.json" P0534-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0534 real "P0534-TSLA-CBOE-20230825-SEP01-PUT" --strict --solution "optimization_problem_sets/08_finance_business/American-Put-With-Stochastic-Rates-And-Volatility_OR(UTD-24)_2010/solutions/real/P0534-TSLA-CBOE-20230825-SEP01-PUT/optimal_solution.json"
```

输入文件 SHA-256 为 `19bf815d15a0b4b5b3f08722b7f91770643cb48e4d30e65a48c1a2e56da8bf81`。
