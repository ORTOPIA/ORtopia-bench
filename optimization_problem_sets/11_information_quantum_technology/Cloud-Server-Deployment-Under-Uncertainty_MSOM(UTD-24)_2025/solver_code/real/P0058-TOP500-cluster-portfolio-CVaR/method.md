# P0058　云服务器扩建与分阶段部署

实例 `P0058-TOP500-cluster-portfolio-CVaR`　|　最优解

## 求解方法

按阶段累积扩建形成的可用服务器容量，把各阶段部署量与累计容量配对核算，检查需求覆盖和跨期衔接。将该部署方案的成本与同一输入的全局下界比较。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 121306.42857142857。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0058 real "P0058-TOP500-cluster-portfolio-CVaR" --strict --solution "optimization_problem_sets/11_information_quantum_technology/Cloud-Server-Deployment-Under-Uncertainty_MSOM(UTD-24)_2025/solutions/real/P0058-TOP500-cluster-portfolio-CVaR/optimal_solution.json"
```

输入文件 SHA-256 为 `8dc59150d3d68370ef08048668a16b7fecf35781e120367b0375c50ec4dc26bc`。
