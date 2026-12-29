# P0051　单种货物可分批取送的车辆行驶安排

实例 `I014`　|　最优解

## 求解方法

完整模型最优 16900。由 EC.2c 和 EC.2k，每个非空平衡弧分量包含车库。两车库合并后各车形成经过共同车库的闭路，所有非零需求站都必须经过。逐三元组核实有向三角不等式，故连接闭路并跳过重复站得到不更贵的单环。子集递推枚举单环下界 16900，原可行解等值。

## 结果

目标值为 16900.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0051 real "I014" --strict --solution "optimization_problem_sets/01a_freight_delivery/Split-Pickup-Delivery-Routing_IJOC(UTD-24)_2023/solutions/real/I014/optimal_solution.json"
```

输入文件 SHA-256 为 `4e35db67df9f1d145d6bf4412f12c423e86a4937f9cc15ba5d1f0c567f105d88`。
