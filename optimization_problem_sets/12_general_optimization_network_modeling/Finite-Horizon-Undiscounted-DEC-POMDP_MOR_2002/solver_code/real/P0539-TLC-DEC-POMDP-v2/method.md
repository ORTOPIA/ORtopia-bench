# P0539　分散车辆调度

实例 `P0539-TLC-DEC-POMDP-v2`　|　最优解

## 求解方法

每窗枚举全部两车私有观测历史下的联合轨迹。末动作对应的序列变量唯一确定本车的所有祖先动作，两车末动作同时活跃的轨迹由该窗数据唯一确定。各窗联合选同一组序列流，保留共同信息约束。

## 结果

目标值为 3403986.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0539 real "P0539-TLC-DEC-POMDP-v2" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Finite-Horizon-Undiscounted-DEC-POMDP_MOR_2002/solutions/real/P0539-TLC-DEC-POMDP-v2/optimal_solution.json"
```

输入文件 SHA-256 为 `f51241c38bd75d347315ff4402026b0e06eb7da869870226d3e94c7e713a28cd`。
