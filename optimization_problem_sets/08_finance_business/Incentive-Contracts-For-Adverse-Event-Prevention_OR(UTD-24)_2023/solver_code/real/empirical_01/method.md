# P0508　按不良事件调整流量分配与激励支付

实例 `empirical_01`　|　最优解

## 求解方法

非负支付给出全合同上界，零支付可预测合同精确达到

1. 原优化式(2.6)的利润为固定项 (Rᵖ−λC)/ρ 减去总折现支付。LL要求支付增量逐路径非负，因此固定项是所有可行合同的上界，未限定状态数。
2. 以最近一次事件当事人为状态，无历史事件时用初行。分配取跳前状态可预测值，承诺效用取更新后状态右连续值，支付恒零。设 Hᵢⱼ 为跳前承诺减去第 j 人发生事件后的承诺。逐项验证 FX、IC、IR、UB 和 PK 零连续漂移与跳跃等式。
3. 全努力时首事件等待时间率为 nλ。对全部状态和当事人核 (ρ+nλ)Wᵢ=RᵃXᵢ+λΣⱼWᵢ(j)。因 nλ/(ρ+nλ)<1，其唯一有界解给出实际折现效用，特别满足 W(0)=u(Γ)。IC 使单边偷懒的生成元收益不增，折现终端有界项趋零。
4. 支付为零，故可行合同的(2.6)值恰等于上界。

## 结果

目标值为 17975.57673545966。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0508 real "empirical_01" --strict --solution "optimization_problem_sets/08_finance_business/Incentive-Contracts-For-Adverse-Event-Prevention_OR(UTD-24)_2023/solutions/real/empirical_01/optimal_solution.json"
```

输入文件 SHA-256 为 `92dab161e3ac2a307fa156a5678f54f06efdbf26148acd633fd3c78b11576478`。
