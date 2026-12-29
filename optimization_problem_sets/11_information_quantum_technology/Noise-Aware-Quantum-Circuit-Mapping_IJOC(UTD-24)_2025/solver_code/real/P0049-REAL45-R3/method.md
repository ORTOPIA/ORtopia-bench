# P0049　考虑噪声与串扰的量子位逐层布局

实例 `P0049-REAL45-R3`　|　最优解

## 求解方法

逐层枚举满足硬件连接条件的量子位映射，按相邻层的改变计入交换代价，并计入每层噪声及同时操作的串扰。穷尽可行分支后取最低代价。

## 结果

目标值为 0.5882715824782397。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0049 real "P0049-REAL45-R3" --strict --solution "optimization_problem_sets/11_information_quantum_technology/Noise-Aware-Quantum-Circuit-Mapping_IJOC(UTD-24)_2025/solutions/real/P0049-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `d517e1bc3b12cf62edd4e6e393da65887647d5b0e004e6ecb9ff322abc04293f`。
