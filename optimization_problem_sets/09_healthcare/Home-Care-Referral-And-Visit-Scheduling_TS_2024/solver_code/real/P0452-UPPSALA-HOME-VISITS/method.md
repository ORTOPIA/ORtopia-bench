# P0452　居家护理转介接收、访问排程、转交与护士路径决策问题

实例 `P0452-UPPSALA-HOME-VISITS`　|　最优解

## 求解方法

将接收、服务访问和转交的收益费用放在同一排程中，逐人核对服务次序和时间限制。对比原始可行值与同一输入的对偶证书。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 5.230633805729167。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0452 real "P0452-UPPSALA-HOME-VISITS" --strict --solution "optimization_problem_sets/09_healthcare/Home-Care-Referral-And-Visit-Scheduling_TS_2024/solutions/real/P0452-UPPSALA-HOME-VISITS/optimal_solution.json"
```

输入文件 SHA-256 为 `14f7959b9d11f00f32e4eeb7900c9b1d7cee568d33f825dbcd69051edaa042ba`。
