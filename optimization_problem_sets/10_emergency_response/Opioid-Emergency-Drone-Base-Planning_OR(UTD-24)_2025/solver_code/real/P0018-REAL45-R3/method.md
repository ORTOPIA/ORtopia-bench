# P0018　阿片类药物过量急救的无人机基地与响应延迟安排

实例 `P0018-REAL45-R3`　|　最优解

## 求解方法

枚举开站子集及各站机数。在分配需求时以非负飞行费用和递增的排队边际延迟剪枝，保留每个可达分配的基地总负荷。

## 结果

目标值为 112.78392911008831。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0018 real "P0018-REAL45-R3" --strict --solution "optimization_problem_sets/10_emergency_response/Opioid-Emergency-Drone-Base-Planning_OR(UTD-24)_2025/solutions/real/P0018-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `718e56bc096c3fa16bd863939624bf006f707b2138833d46598001505940ce33`。
