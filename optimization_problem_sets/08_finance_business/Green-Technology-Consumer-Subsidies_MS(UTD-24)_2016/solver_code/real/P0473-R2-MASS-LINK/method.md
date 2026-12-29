# P0473　新能源车补贴

实例 `P0473-R2-MASS-LINK`　|　下层无界证书

## 求解方法

固定供应商价格为零，沿 q = −t 且 t > 0 的方向检查下层目标变化。原题没有给出阻止这一方向的数量下界，逐条验证无界射线。该证书没有有限目标值，不能作为可行方案评分。

## 核验

核对返回值中的 certificate_checked。无界证书不会通过有限可行解评分。

```sh
python tools/evaluate_solution.py P0473 real "P0473-R2-MASS-LINK" --strict --solution "optimization_problem_sets/08_finance_business/Green-Technology-Consumer-Subsidies_MS(UTD-24)_2016/solutions/real/P0473-R2-MASS-LINK/certificate.json"
```

输入文件 SHA-256 为 `732aa89ce3c8de04a3da67b327078501dde5c5c003bd5f9e13914433d8b4e902`。
