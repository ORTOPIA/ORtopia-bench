# P0543　整值秩一矩阵的拟合与优化

实例 `P0543-REAL45-R3`　|　上下界

## 求解方法

每个对角和穷尽整点圆上的全部向量。交叉零积约束等价于两端偏离指示不能同时为一。按变量对引入有给定边际的连接量，整点上唯一还原二次乘积。

## 结果

下界约为 -28629002311.659，上界约为 -28391882000，相对界宽为 0.8351694%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0543 real "P0543-REAL45-R3" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Integer-Semidefinite-Optimization-With-Rank-At-Most-One_OR(UTD-24)_2022/solutions/real/P0543-REAL45-R3/bounds.json"
```

输入文件 SHA-256 为 `ab1ffd582c8fc8743ee076bb59a47c6884a134a2165e71e8fa61735a0242b05c`。
