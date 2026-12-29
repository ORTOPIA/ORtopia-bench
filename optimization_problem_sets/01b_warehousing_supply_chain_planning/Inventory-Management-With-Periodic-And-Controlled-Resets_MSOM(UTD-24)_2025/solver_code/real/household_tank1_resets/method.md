# P0489　带排空期限的储水库存折现成本最小化问题

实例 `household_tank1_resets`　|　最优解

## 求解方法

有理数更新方程与连续区间凹性证明

1. 按原式负部 min(z,0) 将 −p(z)⁻ 写为 p·max(−z,0)。从旧策略核验值取有理数 B 作待检重置值，不预设最优性。
2. 到龄 k 必清空，V_k(x)=c_r x+B。向后令 G_t(y)=c_u y+E[p(w−y)⁺+q(t)min(w,y)+γV_{t+1}((y−w)⁺)]。不清空的成本为 G_t(y)−c_u x，其中 x≤y≤C。清空成本为 c_r x+B。
3. 终端值为仿射函数。若下一日的值在每个闭单位区间内为凹函数，整数需求使下一库存要么恒为0，要么落入一个闭单位区间，其余项分段仿射，故 G_t 在这些区间内也凹。不清空的最小值可在 y=x 或不小于 x 的整数端点取得。每个区间 [i,i+1] 上 V_t 是清空成本、G_t(x)−c_u x、所有 j≥i+1 的 G_t(j)−c_u x 之最小值，仍为凹函数。由此反推至 t=0，无须限定采购为整数。
4. 在全部整数状态枚举上述端点，按有理数核对 B=min_y G_0(y)=V_0(0)。每次清空后当天重新购水并迎接需求，选择使 G_0 取到 B 的水位。此时连续扩展值满足真实 Bellman 方程，未引入零时间递归。γ<1 且单日费用有界，Bellman 算子是压缩映射，固定点唯一。由空箱与整数需求出发见证始终处于核验状态，成本等于该下界。

## 结果

目标值为 1784.8057453859208。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0489 real "household_tank1_resets" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Inventory-Management-With-Periodic-And-Controlled-Resets_MSOM(UTD-24)_2025/solutions/real/household_tank1_resets/optimal_solution.json"
```

输入文件 SHA-256 为 `9d1074b69fadcd4fe94ba469770e1119d02ec06684ad221664db8f9eb45a5aba`。
