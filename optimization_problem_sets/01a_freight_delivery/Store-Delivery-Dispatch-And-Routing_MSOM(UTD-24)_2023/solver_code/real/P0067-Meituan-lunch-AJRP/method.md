# P0067　当前配送路线与未来司机派遣安排

实例 `P0067-Meituan-lunch-AJRP`　|　最优解

## 求解方法

对当前客户子集枚举所有可行路线并按成本和跨期占用做支配检验。与全部可行的未来人数计划联合取最小值。

## 结果

目标值为 22312.285714285714。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0067 real "P0067-Meituan-lunch-AJRP" --strict --solution "optimization_problem_sets/01a_freight_delivery/Store-Delivery-Dispatch-And-Routing_MSOM(UTD-24)_2023/solutions/real/P0067-Meituan-lunch-AJRP/optimal_solution.json"
```

输入文件 SHA-256 为 `4b436df4abbff32cfa711898de9c2f6b753153fe07f70c54547f807ec1a99a22`。
